module

import Solution

open Kirchhoff.Weights Kirchhoff.Threshold MeasureTheory Set

example (φ f g : ℝ → ℝ) (hφ : IsWeight φ)
    (hj : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) = ⊤)
    (hd : ∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) :
    GlobalString f g := zero_global hφ hj hd

example (γ φ : ℝ → ℝ) (hg : Damping.RegularDamping γ) (hp : IsWeight φ)
    (R a : ℝ) (hr : 1 ≤ R) (ha : 1 < a) :
    Damping.Waits.criterion γ φ < ⊤ ↔
      Summable (fun j : ℕ => (1 + γ (R*a^j)) * (φ (R*a^j) + γ (R*a^j)) / (R*a^j)) :=
  sampling_iff hg hp hr ha

#print axioms Kirchhoff.Threshold.finite_iff
#print axioms Kirchhoff.Threshold.sampling_iff
#print axioms Kirchhoff.Threshold.zero_formula
#print axioms Kirchhoff.Threshold.zero_global
