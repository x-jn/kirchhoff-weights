module

import Solution

/-! Two examples from the introduction at the level of physical initial data. -/

namespace Kirchhoff.Regression

open Weights Weights.Examples Threshold MeasureTheory Set

/- The usual velocity condition gives a global solution for some data
that fail the cubic condition at every positive radius. -/
example : ∃ φ g : ℝ → ℝ, IsWeight φ ∧ ¬ FiniteWeight φ ∧
    InitialEnergy φ 1 (fun _ => 0) g ∧ GlobalString (fun _ => 0) g ∧
    ∀ r : ℝ, 0 < r → ¬ Summable (fun n =>
      Real.exp (r * φ (freq n)) * freq n ^ 3 * coeff g n ^ 2) :=
  cubic_velocity_strict

theorem iterated_divergence_iff (p : ℝ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (iterLogPower p x / x ^ 2)) = ⊤ ↔ p ≤ 1 := by
  rw [zero_top_iff (iterLogPower_weight p), finite_iterLogPower_iff, not_lt]

theorem iterated_breakdown_iff (p : ℝ) :
    Breakdown (iterLogPower p) ↔ 1 < p :=
  (undamped (iterLogPower_weight p)).1.trans
    ((zero_finite_iff (iterLogPower_weight p)).trans (finite_iterLogPower_iff p))

theorem iterated_global_iff (p : ℝ) :
    (∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy (iterLogPower p) r f g) →
      GlobalString f g) ↔ p ≤ 1 :=
  (undamped (iterLogPower_weight p)).2.trans (iterated_divergence_iff p)

/-- One global class and one singular solution with all moments and radii. -/
theorem iterated_boundary :
    (∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy (iterLogPower 1) r f g) →
      GlobalString f g) ∧ Breakdown (iterLogPower 2) :=
  ⟨(iterated_global_iff 1).mpr le_rfl, (iterated_breakdown_iff 2).mpr (by norm_num)⟩

#print axioms Kirchhoff.Weights.cubic_velocity_strict
#print axioms Kirchhoff.Regression.iterated_divergence_iff
#print axioms Kirchhoff.Regression.iterated_breakdown_iff
#print axioms Kirchhoff.Regression.iterated_global_iff
#print axioms Kirchhoff.Regression.iterated_boundary

end Kirchhoff.Regression
