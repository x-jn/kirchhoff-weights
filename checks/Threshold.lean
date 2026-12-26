module

import Solution

open Kirchhoff Kirchhoff.Weights Kirchhoff.Threshold MeasureTheory Set Damping

variable {γ φ : ℝ → ℝ}

example (hγ : RegularDamping γ) (hφ : IsWeight φ) :
    Damping.String.Counterexample γ φ ↔ integral γ φ < ⊤ :=
  Kirchhoff.Threshold.finite_string hγ hφ

example (hγ : RegularDamping γ) (hφ : IsWeight φ) :
    Powers.EveryWeightedGlobal γ φ ↔ integral γ φ = ⊤ :=
  Kirchhoff.Threshold.all_string_data hγ hφ

example (hφ : IsWeight φ) :
    (Breakdown φ ↔ (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤) ∧
    ((∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) → GlobalString f g) ↔
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) = ⊤) :=
  Kirchhoff.Threshold.undamped hφ

example (hγ : RegularDamping γ) (hφ : IsWeight φ)
    (hf : integral γ φ < ⊤) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T ∈ Ioo 0 τ, ∃ w, Damping.String.PhysicalSingularity γ φ T (1001/2) w ∧
      4 * (∫ t in Ico 0 T, Damping.String.spatialPower γ w t) < ε :=
  (Kirchhoff.Threshold.dichotomy.{0,0} hγ hφ).2 hf τ ε hτ hε

#print axioms Kirchhoff.Threshold.finite_string
#print axioms Kirchhoff.Threshold.all_string_data
#print axioms Kirchhoff.Threshold.undamped
#print axioms Kirchhoff.Threshold.dichotomy
#print axioms Kirchhoff.Threshold.closed_estimates
#print axioms Kirchhoff.Threshold.closed_estimates_zero
