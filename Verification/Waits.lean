module

import Solution

/-!
# Acceptance tests for Lemma 3.3

These tests apply declarations from the solution. The test for H3 includes
summability for every `R ≥ 1` and the limit of the cost. The construction
test starts with an arbitrary exponent below one.
-/

open Filter MeasureTheory Set Topology Damping.Waits

namespace Verification.Waits

variable {γ φ : ℝ → ℝ} {a C θ : ℝ} {k : ℕ}
  (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
  (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
  (hfin : IntegrableOn (fun x : ℝ => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
  (ha : 1 < a) (hC : 1 ≤ C)

include hγ hγ0 hφ hφ0

theorem finiteCriterion :
    IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1) ↔
      (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal ((1 + γ r) * (φ r + γ r) / r ^ 2)) < ⊤ :=
  Damping.Waits.finite_iff hγ hγ0 hφ hφ0

theorem infiniteCriterion :
    ¬ IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1) ↔
      (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal ((1 + γ r) * (φ r + γ r) / r ^ 2)) = ⊤ :=
  Damping.Waits.infinite_iff hγ hγ0 hφ hφ0

include hfin ha hC

theorem costs (hshift : C ≤ a ^ k) :
    (∀ R ≥ 1, Summable (fun j => long γ φ (tail γ φ) R a C k j * ups γ R a C j /
      freq R a j)) ∧
    Tendsto (fun R => ∑' j, long γ φ (tail γ φ) R a C k j * ups γ R a C j /
      freq R a j) atTop (𝓝 0) := by
  exact Damping.Waits.h3 hγ hγ0 hφ hφ0 hfin ha hC hshift

theorem construction (hθ : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ t / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ C ≤ a ^ (k - 1) ∧ Damping.Waits.Admissible γ φ a C t k := by
  exact Damping.Waits.exists_admissible hγ hγ0 hφ hφ0 hfin ha hC hθ hregular

theorem offset (hk : 1 ≤ k) (hshift : C ≤ a ^ (k - 1))
    (hθ : 0 < θ) (hθ' : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ C * (R * a ^ l) →
      φ n ≤ Real.sqrt (tail γ φ (R * a ^ l)) * long γ φ (tail γ φ) R a C k (l - 1) := by
  have hw := Damping.Waits.admissible hγ hγ0 hφ hφ0 hfin ha hC hk hshift hθ hθ' hregular
  filter_upwards [hw.1] with R hR
  exact hR.2

#print axioms Damping.Waits.finite_iff
#print axioms Damping.Waits.infinite_iff
#print axioms Damping.Waits.h3
#print axioms Damping.Waits.exists_admissible
#print axioms Verification.Waits.finiteCriterion
#print axioms Verification.Waits.infiniteCriterion
#print axioms Verification.Waits.offset
#print axioms Verification.Waits.costs
#print axioms Verification.Waits.construction

end Verification.Waits
