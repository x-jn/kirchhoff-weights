module

public import Unified.ForecastRestored
public import Unified.StageAnchor

@[expose] public section

/-!
# Constructing the input from the old signed orbit

The last coordinates are taken from the physical path. The band data
are required only on the completed future of an old label. In
particular no information about the trial on the appended edge enters
the product or the line equation below.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits Finset
open Cascade.EdgeTypes (I S)
open Cascade.MarkedFrames (Block)
open Weights.Phase (travel)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Restore.Clock σ p M}
    {a R α β G E : ℝ} {ω : Label → ℝ} {z : c.Path} {r : Restore.Run}
    {q : Passive.Constants} {U : ℕ → ℝ} {γ : ℝ → ℝ}
    {P Q : Cascade.Trial.Active.Periods (S (p := p) (σ := σ))}
    {Y : c.State} {A : Weights.Inverse.Bands c.m S}

theorem removal_scale (h : Schedule a R U c.short c.long)
    (hα : 0 < α) (b : c.Slot) (hb : b.future = true) :
    Real.exp (-α * (incoming c.short c.long (b.edge.val+1):ℝ)) ≤
      cutoff α c.short (c.slotLabel b).1 ^ 4 := by
  have he := Weights.Phase.removal_gen (c.slotLabel b)
  rw [(c.slotLabel_remove b hb).2] at he
  have ht := Weights.Phase.minimum_ge h (b.edge.val+1)
  rw [he] at ht
  rw [cutoff,← Real.exp_natCast_mul,Real.exp_le_exp]
  norm_num
  change c.short (c.slotLabel b).1 ≤ (incoming c.short c.long (b.edge.val+1):ℝ) at ht
  linarith only [mul_le_mul_of_nonneg_left ht hα.le]

theorem removed_of_slot
    (h : c.Equations a R β ω (fun i => √β * γ (ω i)) z r)
    (hline : Weights.Inverse.OnLines c.m I P Q A Y z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (ε : ℕ → ℝ) (b : c.Slot) (hb : b.future = true)
    (hz : ‖b.active z.1‖ ≤ q.E * cutoff α c.short (c.slotLabel b).1 ^ 4)
    {o : ℕ} (h₁ : b.inner ≤ o) (h₂ : o ≤ c.N)
    (ha : b.product A = adjugate (travel
      (c.transfer a R β ω (fun i => √β * γ (ω i)) r b) b.inner o))
    {f : ℕ → ℝ} (hf : Passive.FutureData
      (c.transfer a R β ω (fun i => √β * γ (ω i)) r b) r.D f
      (b.vector P Q) b.inner o c.N q.B q.c α (c.short (c.slotLabel b).1)) :
    Removed q a R α β (γ (ω (c.slotLabel b))) c.short c.long c.out M
      (c.slotLabel b).1 ((terminal c β ε z).z (c.slotLabel b)) := by
  refine ⟨b.inner,o,c.transfer a R β ω (fun i => √β * γ (ω i)) r b,r.D,f,b.vector P Q,
    fun j => asPair.symm (c.state β ε z j (c.slotLabel b)),b.active z.1,
    h₁,h₂,hf,b.vector_unit hl hr,hz,?_,?_,?_,?_⟩
  · rw [← ha]
    exact b.line_mem hline
  · exact congrArg asPair.symm (anchor c h.agrees β ε b)
  · exact fun _ hj => future_motion c h ε b hb hj
  · exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm

theorem from_signed_stage
    (h : c.Equations a R β ω (fun i => √β * γ (ω i)) z r)
    (hline : Weights.Inverse.OnLines c.m I P Q A Y z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (ε : ℕ → ℝ) (h₀ : z.2.2 0 = E) (hs : c.Small α z)
    (hw : Schedule a R U c.short c.long) (hα : 0 < α) (hp : Allowed c.short c.long W c.out)
    (hc : ∀ j < c.N, 0 ≤ c.cost a R (fun i => √β * γ (ω i)) r j ∧
      c.cost a R (fun i => √β * γ (ω i)) r j ≤ G * radius a R U c.short c.long c.out j)
    (hz : ∀ b : c.Slot, b.future = true → c.slotLabel b ∈ oldLabels K M →
      ‖b.active z.1‖ ≤ q.E * Real.exp (-α * (incoming c.short c.long (b.edge.val+1):ℝ)))
    (hband : ∀ b : c.Slot, b.future = true → c.slotLabel b ∈ oldLabels K M →
      let T := c.transfer a R β ω (fun i => √β * γ (ω i)) r b
      ∃ (o : ℕ) (f : ℕ → ℝ), b.inner ≤ o ∧ o ≤ c.N ∧
        b.product A = adjugate (travel T b.inner o) ∧
        Passive.FutureData T r.D f (b.vector P Q) b.inner o c.N q.B q.c α
          (c.short (c.slotLabel b).1)) :
    Input q a R α β E G U c.short c.long ω γ c.out K W M
      (c.cost a R (fun i => √β * γ (ω i)) r) (terminal c β ε z) := by
  refine ⟨hp,terminal_energy c h h₀ ε,hc,terminal_small c h.agrees hs β ε,?_⟩
  intro i hi
  have he := old_before hi
  obtain ⟨b,hb,rfl⟩ := c.future_slot (show Cascade.removeEdge i < M by omega)
  obtain ⟨o,f,h₁,h₂,ha,hf⟩ := hband b hb hi
  exact removed_of_slot h hline hl hr ε b hb
    ((hz b hb hi).trans (mul_le_mul_of_nonneg_left (removal_scale hw hα b hb) q.hE))
    h₁ h₂ ha hf

end Kirchhoff.Unified.Forecast
