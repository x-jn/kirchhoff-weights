module

public import Damping.Sparse
public import Damping.GrowthBounds
public import Damping.WaitsTail

@[expose] public section

/-!
# Application to the explicit waits of Lemma 3.3

The only data estimate required from the construction is (eq:coeff),
together with the frequency cap and vanishing off its labels.
-/

open Filter MeasureTheory Set
open Damping.Waits

namespace Damping.Sparse

variable {γ φ : ℝ → ℝ} {R a A μ C : ℝ} {k : ℕ}

/-- The logarithmic part of the short wait survives in the long wait. -/
theorem long_ge_log_sq (hγ0 : ∀ x ≥ 0, 0 ≤ γ x) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (j : ℕ) :
    Real.log (R * a ^ j) ^ 2 ≤ long γ φ (tail γ φ) R a A k j := by
  have h₁ := one_le_freq hR ha.le
  have hu : 0 ≤ ups γ R a A j :=
    add_nonneg zero_le_one (hγ0 _ (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans (h₁ _))))
  exact (le_add_of_nonneg_left hu).trans
    (le_add_of_nonneg_right (phi_nonneg hφ0 (h₁ (j + k))))

/-- Equation (eq:data) under the finite dichotomy criterion, using the
actual tail integral and actual long waits. The exponent hypotheses on the
damping are not needed for this particular implication. -/
theorem summable_of_finite {D : Type*} (F : D) {ω : ℕ → D → ℕ} {u₀ u₁ : ℕ → ℝ}
    (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : IntegrableOn (fun x : ℝ => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k - 1))
    (hω : ∀ l d, (ω l d : ℝ) ≤ A * freq R a l)
    (hoff : ∀ n : ℕ, 1 ≤ n → ¬ (∃ l d, n = ω l d) → u₀ n = 0 ∧ u₁ n = 0)
    (hcoeff : ∀ l d, 1 ≤ l → (l,d) ≠ (1,F) →
      |u₀ (ω l d)| + |u₁ (ω l d)| ≤
        C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (l - 1))) :
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      Summable (fun n : ℕ => Real.exp (Θ * φ n) * (n : ℝ) ^ q *
        (u₀ n ^ 2 + u₁ n ^ 2)) := by
  have hi := density_integrable hγ hγ0 hφ hφ0 hfin
  exact summable F (zero_lt_one.trans_le hR) ha (zero_lt_one.trans_le hA) hμ
    (tail_tendsto_zero hi) (long_ge_log_sq hγ0 hφ0 hR ha hA)
    (weight_le_long hγ0 hφ hφ0 (tail_antitone hγ0 hφ0 hi) (tail_pos hγ0 hφ0 hi)
      ha hA hk hshift hR)
    hω hoff hcoeff

end Damping.Sparse
