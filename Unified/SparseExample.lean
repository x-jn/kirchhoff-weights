module

public import Weights.SparseJumps
public import Weights.SparseComparison
public import Unified.Record

@[expose] public section

/-!
# A singular pair beyond the earlier comparison test

The cumulative steps have finite integral, but no constant multiple of
a positive weight satisfying the phase condition can dominate them on
a tail. The singular solution is obtained for the steps themselves.
-/

open Filter Real Kirchhoff.Registration
namespace Kirchhoff.Weights.SparseJumps

theorem admissible : Weight weight :=
  ⟨monotone.monotoneOn _, fun x _ => nonneg x⟩

theorem cost_at_threshold (k : ℕ) :
    log 2 ≤ log (threshold k) * (weight (threshold k) / threshold k) :=
  normalized_height (k := k) rfl (jump k)

/-- Comparison fails even if tested only at integer frequencies. -/
theorem no_majorant {ψ : ℝ → ℝ} (hψ : 0 < ψ 1)
    (hc : PhaseCondition ψ) {C : ℝ} (hC : 0 < C) :
    ¬ ∀ᶠ n : ℕ in atTop, weight n ≤ C * ψ n := by
  intro h
  apply no_comparison threshold_atTop (log_pos (by norm_num : (1 : ℝ) < 2))
    cost_at_threshold hc hψ hC
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  filter_upwards [(ht.comp ht).eventually h] with k hk
  simpa only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, threshold] using hk

/-- One real pair satisfies all the radii and all positive power weights
for the explicit staircase with integral two. -/
theorem singular :
    ∃ T > 0, ∃ f g u, AllStringData weight f g ∧
      StringClassical (fun _ => 0) u T f g ∧
      (∀ t ∈ Set.Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧ StringBlowup u T := by
  apply (undampedStringBlowup admissible).mp
  rw [integral_eq_two]
  norm_num

end Kirchhoff.Weights.SparseJumps
