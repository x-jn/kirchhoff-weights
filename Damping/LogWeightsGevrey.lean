module

public import Damping.LogWeightsBasic

@[expose] public section

/-!
# One logarithmic weight for every supercritical Gevrey order

The weight and data are fixed before the Gevrey order and radius are chosen.
-/

noncomputable section

open Real Filter

namespace Damping.LogWeights

/-- The chosen weight eventually dominates the Gevrey exponent, even for an
arbitrarily prescribed positive radius. -/
theorem supercritical_eventually {σ s r : ℝ} (hσ : σ ≤ 1/4)
    (hs : 1 / (1 - 2 * σ) < s) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, 2 * r * x ^ (1 / s) ≤ weight σ x := by
  have ha : 0 < 1 - 2 * σ := by linarith
  have hs0 := (one_div_pos.mpr ha).trans hs
  have hg := sub_pos.mpr ((one_div_lt hs0 ha).mpr hs)
  have ho := ((isLittleO_log_rpow_rpow_atTop 2 hg).const_mul_left (8 * r)).eventuallyLE
  filter_upwards [ho, eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 4]
    with x h hx hlog
  rw [rpow_two, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  have hd : 0 < 4 + log x := by linarith
  refine (le_div_iff₀ (pow_pos hd 2)).mpr ?_
  calc
    2 * r * x ^ (1 / s) * (4 + log x) ^ 2
      ≤ 2 * r * x ^ (1 / s) * (2 * log x) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hd.le (by linarith) _
    _ = (8 * r * log x ^ 2) * x ^ (1 / s) := by ring
    _ ≤ x ^ (1 - 2 * σ - 1 / s) * x ^ (1 / s) :=
      mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le _)
    _ = x ^ (1 - 2 * σ) := by rw [← rpow_add hx, sub_add_cancel]

/-- The single instance `Θ = q = 1` of the coefficient estimate suffices.
The zero index is immaterial to summability. -/
theorem supercritical_summable {σ : ℝ} (hσ : σ ≤ 1/4) {u₀ u₁ : ℕ → ℝ}
    (hu : Summable (fun n : ℕ =>
      exp (weight σ (n : ℝ)) * (n : ℝ) * ((u₀ n)^2 + (u₁ n)^2))) :
    ∀ s : ℝ, 1 / (1 - 2 * σ) < s → ∀ r : ℝ, 0 < r →
      Summable (fun n : ℕ =>
        exp (2 * r * (n : ℝ) ^ (1 / s)) * ((u₀ n)^2 + (u₁ n)^2)) := by
  intro s hs r hr
  apply hu.of_norm_bounded_eventually_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (supercritical_eventually hσ hs hr),
    eventually_ge_atTop 1] with n hn hn1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr hn).trans (le_mul_of_one_le_right (exp_pos _).le hnr))
    (by positivity)

/-- Specialization of (eq:data) to the same pair, with separate Gevrey
estimates for both components at every supercritical order and radius. -/
theorem supercritical_components {σ : ℝ} (hσ : σ ≤ 1/4) {u₀ u₁ : ℕ → ℝ}
    (hu : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      Summable (fun n : ℕ => exp (Θ * weight σ (n : ℝ)) *
        (n : ℝ) ^ q * ((u₀ n)^2 + (u₁ n)^2))) :
    ∀ s : ℝ, 1 / (1 - 2 * σ) < s → ∀ r : ℝ, 0 < r →
      Summable (fun n : ℕ => exp (2 * r * (n : ℝ) ^ (1 / s)) * (u₀ n)^2) ∧
      Summable (fun n : ℕ => exp (2 * r * (n : ℝ) ^ (1 / s)) * (u₁ n)^2) := by
  intro s hs r hr
  have h := hu 1 zero_lt_one 1 zero_lt_one
  simp only [one_mul, Real.rpow_one] at h
  have hp := supercritical_summable hσ h s hs r hr
  constructor
  · exact Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (exp_pos _).le) hp
  · exact Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (exp_pos _).le) hp

end Damping.LogWeights
