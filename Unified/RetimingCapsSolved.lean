module

public import Unified.StageEquations
public import Unified.TrialModel
public import Unified.RestoreBands
public import Unified.InverseBandsClock
public import Unified.ForecastRestored
public import Unified.RestoreFinite
public import Damping.SparseTrace
public import Unified.RestoreGates

@[expose] public section

/-!
# Both passive recurrences of the preceding physical shot
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Directions Finset
open Cascade.Trial.Active (Periods)
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K : ℕ} [NeZero p]
    {a R β α μ E l T : ℝ} {ω δ : Label → ℝ} {γ : ℝ → ℝ}
    {e : ℕ → ℕ} {F G : Periods (S (p := p) (σ := σ))}

private theorem past_motion {c : Clock σ p M} {z : c.Path} {r : Run}
    (h : c.Equations a R β ω δ z r) (ε : ℕ → ℝ)
    (b : c.Slot) (hb : b.future = false) {j : ℕ} (hj : j < b.inner) :
    asPair.symm (c.state β ε z (j+1) (c.slotLabel b)) =
      Passive.physical (c.transfer a R β ω δ r b) (c.exponentAt a R δ r b) j
        (asPair.symm (c.state β ε z j (c.slotLabel b))) := by
  obtain ⟨u,hu⟩ := b.index_surjective (hj.le.trans (c.inner_le b)) (by simpa [hb] using hj.le)
  obtain ⟨v,hv⟩ := b.index_surjective ((show j+1 ≤ b.inner from hj).trans (c.inner_le b))
    (by simpa [hb] using (show j+1 ≤ b.inner from hj))
  have hx := c.state_passive β ε h.agrees b u
  have hy := c.state_passive β ε h.agrees b v
  rw [hu] at hx
  rw [hv] at hy
  rw [hy,hx,h.passive b u v (by omega),ContinuousLinearEquiv.symm_apply_apply,hu]

variable {c : Clock σ p (M+1)} {Z : c.before.State}

local notation "δ₁" => dragOf β ω γ

theorem prior_slot_solved (y : c.before.Shot a R β α μ E l T ω δ₁)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hy : Weights.Inverse.OnLines c.before.m I F G
      (c.before.bandsAt a R β ω δ₁ e K y.r) Z y.z.1)
    (r : Run) (b : c.Slot) (hl : (c.slotLabel b).1 + K + 3 ≤ M/4) :
    c.Solved (fun i j => c.before.state β y.ε y.z j i) a R e K
      (runTrace c β ω γ r) (runTrace c.before β ω γ y.r)
      (c.before.reduced a R β ω δ₁ y.r) b (b.vector F G) := by
  have ha := (Forecast.Start.old_anchor c b hl).1
  have hm : b.markIndex < M := by
    unfold Passive.Slot.markIndex
    split <;> omega
  let b₀ : c.before.Slot := b.predecessor hm
  have hi : b₀.inner = b.inner := (c.before.slot_inner b₀).trans (c.slot_inner b).symm
  have hx := b₀.line_mem hy
  rw [← Forecast.anchor c.before y.equations.agrees β y.ε b₀] at hx
  unfold bandsAt at hx
  cases hb : b.future with
  | false =>
    have hb₀ : b₀.future = false := hb
    have hstop : b₀.inner = Weights.Phase.pastStop c.before.short c.before.long e
        (c.before.slotLabel b₀) := hi.trans (c.past_inner_eq he b hb)
    rw [c.before.bandProducts_past e K _ b₀ hb₀, pastProduct,
      ← hstop] at hx
    simp only [Solved,hb,Bool.false_eq_true,ite_false,← hi]
    exact ⟨hx, fun j hj => past_motion y.equations y.ε b₀ hb₀ hj⟩
  | true =>
    have hb₀ : b₀.future = true := hb
    have hstart : b₀.inner = Weights.Phase.futureStart c.before.short c.before.long e
        (c.before.slotLabel b₀) := hi.trans (c.future_inner_eq he b hb)
    rw [c.before.bandProducts_future e K _ b₀ hb₀, futureProduct,
      ← hstart] at hx
    simp only [Solved,hb,ite_true,← hi]
    exact ⟨hx, fun j hj => Forecast.future_motion c.before y.equations y.ε b₀ hb₀ hj⟩

end Kirchhoff.Unified.Stage.Restore.Clock
