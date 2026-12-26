module

import Solution

/-! The staircase of the comparison paragraph and the physical conclusion. -/
open Kirchhoff.Registration Kirchhoff.Weights.SparseJumps
open MeasureTheory Filter Set

example : Weight weight ∧
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (weight x / x^2)) = 2 :=
  ⟨admissible, integral_eq_two⟩

example (k : ℕ) :
    Real.log 2 ≤ Real.log (threshold k) * (weight (threshold k) / threshold k) :=
  cost_at_threshold k

example {ψ : ℝ → ℝ} (hψ : 0 < ψ 1) (hc : PhaseCondition ψ)
    {C : ℝ} (hC : 0 < C) : ¬ ∀ᶠ n : ℕ in atTop, weight n ≤ C * ψ n :=
  no_majorant hψ hc hC

example : ∃ T > 0, ∃ f g u, AllStringData weight f g ∧
    StringClassical (fun _ => 0) u T f g ∧
    (∀ t ∈ Ico 0 T, stringEnergy u t = stringEnergy u 0) ∧ StringBlowup u T :=
  singular

#print axioms Kirchhoff.Weights.SparseJumps.summable_terms
#print axioms Kirchhoff.Weights.SparseJumps.integral_eq_two
#print axioms Kirchhoff.Weights.SparseJumps.admissible
#print axioms Kirchhoff.Weights.SparseJumps.cost_at_threshold
#print axioms Kirchhoff.Weights.SparseJumps.PhaseCondition.bound
#print axioms Kirchhoff.Weights.SparseJumps.no_majorant
#print axioms Kirchhoff.Weights.SparseJumps.singular
