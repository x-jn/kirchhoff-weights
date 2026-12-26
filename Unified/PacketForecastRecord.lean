module

public import Unified.PacketInverseRecord
public import Unified.ForecastFuture

@[expose] public section

/-!
# Decay of the centre of a retained packet

The centre recurrence and its line at removal belong to the same
record. Using the matrix for the true coefficient keeps the old
product bound valid without changing any period to its nominal one.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.Directions Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open Weights.Phase (futureStart futureStop futureDivisors future_order)
open Damping.Transfer.Modal (Trace)
open Forecast (old_before oldLabels removal_scale removed_size EdgeBox)
open Damping.Waits (cutoff incoming)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {a R α μ θ B L C : ℝ}
    {U : ℕ → ℝ} {e : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {A : Label → ℕ → Op} {G : Trace Label} {z : c.Path} {X : c.State}

theorem Record.old_size (h : Record c q a R α μ e K route θ P Q X z G A)
    (u : Passive.Uniform q a R α μ U c.short c.long K W)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hw : EdgeBox a R G.base B L C U c.short c.long G.frequency G.friction M)
    (hp : Allowed c.short c.long W c.out)
    (hz : ∀ b : c.Slot, b.future = true → c.slotLabel b ∈ oldLabels K (M+1) →
      ‖b.active z.1‖ ≤ q.E * Real.exp (-α * (incoming c.short c.long (b.edge.val+1):ℝ)))
    (hb : ∀ b : c.Slot, c.Reading e K A route b
      (b.product (c.bandProducts e K A)) (b.vector P Q))
    {i : Label} (hi : i ∈ oldLabels K (M+1)) {j : ℕ}
    (hs : c.center (removeEdge i+1) ≤ j) (hj : j ≤ c.N) :
    Weights.Old.length (c.read j i z) ≤
      2*q.E * √(cutoff α c.short i.1) * cutoff α c.short i.1 ^ 3 := by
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
  let T := A (c.slotLabel b)
  let o := futureStop c.short c.long e K (M+1) (c.slotLabel b)
  let f := futureDivisors route c.short c.long e K (M+1) A (c.slotLabel b)
  have ho : b.inner ≤ o := by
    rw [c.future_inner_eq he b hf]
    exact future_order _ _ _ _ hn
  obtain ⟨hv,hprod⟩ := (hb b).future hf
  have hfuture : Passive.FutureData T G.duration f (b.vector P Q) b.inner o c.N
      q.B q.c α (c.short (c.slotLabel b).1) := by
    rw [c.future_inner_eq he b hf,Clock.N,Clock.center,he]
    exact h.data.future _ (mem_support.mp hx) hn _ (hb b).unit hv
  have ha : b.product (c.bandProducts e K A) =
      adjugate (Weights.Phase.travel T b.inner o) := by
    rw [c.future_inner_eq he b hf]
    exact hprod
  have hlin : asPair.symm (b.active z.1) ∈
      line (adjugate (Weights.Phase.travel T b.inner o)) (b.vector P Q) := by
    rw [← ha]
    exact b.line_mem h.lines
  have hu := u.clock hp hw.upper (hw.sign _ hx) (hw.drag _ hx _ (hw.hi _ hx))
  have hy := (hz b hf hi).trans (mul_le_mul_of_nonneg_left
    (removal_scale hw.schedule u.damping.alpha b hf) q.hE)
  have hx₀ := c.read_passive h.matches_path b (b.bound c.N)
  rw [b.index_bound] at hx₀
  have hsize := removed_size
    (x := fun s => asPair.symm (c.read s (c.slotLabel b) z)) hfuture hu
    (u.displacement _) u.future ho hsj hj (hb b).unit hy hlin
    (congrArg asPair.symm (hx₀.trans (h.matches_path.2 b).symm))
    (fun k hk => h.recurrence b k (Finset.mem_Ico.mp hk).2
      (by rw [hf,ite_eq_left rfl]; exact (Finset.mem_Ico.mp hk).1))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hsize
  exact hsize

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
