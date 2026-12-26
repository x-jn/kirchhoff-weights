module

public import Damping.LogWeightsDamping
public import Damping.LogWeightsGevrey
public import Damping.Powers

@[expose] public section

/-!
# Logarithmic applications of the damping criterion

The comparisons below concern convergence of the integral in (eq:dini)
and summability of the data in (eq:data). They do not assume an existence
theorem for solutions of the equation.
-/

noncomputable section

open Real Set Filter MeasureTheory

namespace Damping.LogWeights

/-- The full zero-weight criterion for every monotone realization of the
logarithmic tail. This also applies to `damping p` by `damping_eventuallyEq`. -/
theorem log_damping_iff {p : ℝ} {γ : ℝ → ℝ} (hm : MonotoneOn γ (Ici 1))
    (hn : ∀ x ≥ 1, 0 ≤ γ x) (he : γ =ᶠ[atTop] profile p) :
    IntegrableOn (fun x => (1 + γ x) * (0 + γ x) / x ^ 2) (Ioi 1) ↔ 1/2 < p :=
  (Powers.zeroWeight_iff hm hn).trans (log_damping_square_iff hm hn he)

/-- Divergence includes the borderline `p = 1/2`. Positivity and the two
monotonicities for this law are in `damping_pos`, `damping_monotone` and
`damping_ratio_mono`. -/
theorem damping_diverges_iff (p : ℝ) :
    (¬ IntegrableOn (fun x => (1 + damping p x) * (0 + damping p x) / x ^ 2)
      (Ioi 1)) ↔ p ≤ 1/2 := by
  rw [log_damping_iff ((damping_monotone p).monotoneOn _)
    (fun x _ => (damping_pos p x).le) (damping_eventuallyEq p), not_lt]

/-- The single weight used for the blow-up implication in Corollary 1.3
meets the full finite-integral test at each subcritical power. -/
theorem weight_dini {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    IntegrableOn (fun x =>
      (1 + Powers.power δ σ x) * (weight σ x + Powers.power δ σ x) / x ^ 2) (Ioi 1) :=
  (Powers.subcritical_iff hδ hσ hlt (weight_mono hlt.le)
    (fun _ hx => weight_nonneg hx)).mpr (weight_integrable σ)

/-- For fixed damping, one admissible weight works for every order and
radius. The coefficient sequences can be chosen before either parameter.
This statement specifies a weight, without asserting that blow-up data exist. -/
theorem common_weight {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ (Ici 1) ∧ (∀ x ≥ 1, 0 ≤ φ x) ∧
      IntegrableOn (fun x =>
        (1 + Powers.power δ σ x) * (φ x + Powers.power δ σ x) / x ^ 2) (Ioi 1) ∧
      ∀ u₀ u₁ : ℕ → ℝ, (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
        Summable (fun n : ℕ =>
          exp (Θ * φ (n : ℝ)) * (n : ℝ) ^ q * ((u₀ n)^2 + (u₁ n)^2))) →
      ∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
        Summable (fun n : ℕ => exp (2 * r * (n : ℝ) ^ (1 / s)) * (u₀ n)^2) ∧
        Summable (fun n : ℕ => exp (2 * r * (n : ℝ) ^ (1 / s)) * (u₁ n)^2) :=
  ⟨weight σ, weight_mono hlt.le, fun _ hx => weight_nonneg hx, weight_dini hδ hσ hlt,
    fun _ _ hu => supercritical_components hlt.le hu⟩

end Damping.LogWeights
