module

public import Unified.ForecastPrepared

@[expose] public section

/-!
# The old-size estimate on the entire physical interval

This version follows the actual trajectory rather than discarding it
at the terminal observation. The exponential scale at the removal
node supplies the fourth power and the future bound costs one half.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Cascade.Directions Stage
open Cascade.MarkedFrames (Block)
open Cascade.EdgeTypes (I S)
open Weights.Phase (futureStart futureStop futureDivisors future_order middle_strict)
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Restore.Clock σ p (M+1)}
    {a R α μ β G E : ℝ} {ω : Label → ℝ} {z : c.Path} {r : Restore.Run}
    {q : Passive.Constants} {U : ℕ → ℝ} {γ : ℝ → ℝ} {route : HalfStay.Route}
    {P Q : Cascade.Trial.Active.Periods (S (p := p) (σ := σ))}
    {Y : c.State} {A : Weights.Inverse.Bands c.m S} {e : ℕ → ℕ}

theorem old_size {B F C : ℝ} (u : Passive.PreparedTrial q a R α μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ r) (transfers c a R β ω γ r) route)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (h : c.Equations a R β ω (fun i => √β * γ (ω i)) z r)
    (hline : Weights.Inverse.OnLines c.m I P Q A Y z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (ε : ℕ → ℝ)
    (hw : EdgeBox a R β B F C U c.short c.long ω γ M)
    (hz : ∀ b : c.Slot, b.future = true → c.slotLabel b ∈ oldLabels K (M+1) →
      ‖b.active z.1‖ ≤ q.E * Real.exp (-α * (Damping.Waits.incoming c.short c.long (b.edge.val+1):ℝ)))
    (hb : ∀ b : c.Slot, c.Reading e K (transfers c a R β ω γ r) route b
      (b.product A) (b.vector P Q))
    {i : Label} (hi : i ∈ oldLabels K (M+1)) {j : ℕ}
    (hs : c.center (removeEdge i+1) ≤ j) (hj : j ≤ c.N) :
    Weights.Old.length (c.state β ε z j i) ≤
      2*q.E * √(Damping.Waits.cutoff α c.short i.1) * Damping.Waits.cutoff α c.short i.1 ^ 3 := by
  have hp : Allowed c.short c.long W c.out := by
    rw [he]
    exact Weights.Phase.common_allowed _ _ u.extra
  have he₁ := old_before hi
  obtain ⟨b,hf,rfl⟩ := c.future_slot (show removeEdge i < M+1 by omega)
  have hx := c.slotLabel_mem b
  have hn : removeEdge (c.slotLabel b)+1 ≤ M+1 := by
    rw [(c.slotLabel_remove b hf).2]
    exact b.edge.isLt
  have hsj : b.inner ≤ j := by
    rw [c.slot_inner,hf]
    rw [(c.slotLabel_remove b hf).2] at hs
    exact hs
  let T := c.transfer a R β ω (fun i => √β * γ (ω i)) r b
  let o := futureStop c.short c.long e K (M+1) (c.slotLabel b)
  let f := futureDivisors route c.short c.long e K (M+1) (transfers c a R β ω γ r)
    (c.slotLabel b)
  have ho : b.inner ≤ o := by
    rw [c.future_inner_eq he b hf]
    exact future_order _ _ _ _ hn
  obtain ⟨hv,hprod⟩ := (hb b).future hf
  have hfuture : Passive.FutureData T r.D f (b.vector P Q) b.inner o c.N
      q.B q.c α (c.short (c.slotLabel b).1) := by
    rw [c.future_inner_eq he b hf,Restore.Clock.N,Restore.Clock.center,he]
    exact u.future (Restore.mem_support.mp hx) hn (hb b).unit hv
  have ha : b.product A = adjugate (Weights.Phase.travel T b.inner o) := by
    rw [c.future_inner_eq he b hf]
    exact hprod
  have hlin : asPair.symm (b.active z.1) ∈
      line (adjugate (Weights.Phase.travel T b.inner o)) (b.vector P Q) := by
    rw [← ha]
    exact b.line_mem hline
  have hu := u.uniform.clock hp hw.upper (hw.sign _ hx)
    (hw.drag _ hx _ (hw.hi _ hx))
  have hy := (hz b hf hi).trans (mul_le_mul_of_nonneg_left
    (removal_scale hw.schedule u.uniform.damping.alpha b hf) q.hE)
  have hsize := removed_size
    (x := fun s => asPair.symm (c.state β ε z s (c.slotLabel b))) hfuture hu
    (u.uniform.displacement _) u.uniform.future ho hsj hj (b.vector_unit hl hr) hy hlin
    (congrArg asPair.symm (anchor c h.agrees β ε b))
    (fun _ h' => future_motion c h ε b hf h')
  rw [ContinuousLinearEquiv.apply_symm_apply] at hsize
  exact hsize

end Kirchhoff.Unified.Forecast
