module

public import Unified.RestoreFinite
public import Unified.StageEnergyBox
public import Unified.ForecastRestored

@[expose] public section

/-!
# All signed readings of a completed physical shot

The energy-root conditions are consequences of arrival at each
noninitial node. No separate positivity assumptions on the old margins
are needed in the next prediction.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Restore.Clock σ p M}
    {a R β α μ E d T : ℝ} {ω δ : Label → ℝ} {U : ℕ → ℝ}

theorem roots (y : c.Shot a R β α μ E d T ω δ)
    (hw : Schedule a R U c.short c.long) (hω : ∀ i ∈ Restore.support M, 0 < ω i)
    (s : ℕ) (hs : s ≤ c.N) :
    |y.ε s| = 1 ∧ 0 ≤ c.margin β y.z s := by
  cases s with
  | zero => exact ⟨y.orientation,y.root⟩
  | succ s =>
    exact ⟨(y.stop.arrival hw.apos hw.rpos hω hs).1,
      (y.equations.arrival y.launch y.stop hw.apos hw.rpos hω y.orientation y.root hs).2.1.le⟩

theorem energy_history (y : c.Shot a R β α μ E d T ω δ) :
    y.z.2.2 = energyUpdate E (c.cost a R δ y.r) c.N :=
  energyUpdate_unique y.first y.equations.account

theorem terminal_reading (y : c.Shot a R β α μ E d T ω δ)
    (hw : Schedule a R U c.short c.long) (hω : ∀ i ∈ Restore.support M, 0 < ω i)
    (e : Fin M) (he : e.val+1 = M) :
    c.parameters β y.ε y.z e (Cascade.UniformInverse.last _ _) =
      parameter (incomingPassive M) β (terminal c β y.ε y.z) := by
  have ht := roots y hw hω c.N le_rfl
  exact terminal_parameter c e he ht.1 ht.2

end Kirchhoff.Unified.Forecast
