module

public import Damping.LogWeights

@[expose] public section

/-!
# Testing the exact data-side logarithmic boundary

This applies the full criterion to a family interpolating between the
critical Gevrey exponent and the common supercritical weight of Section 3.
-/

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology

namespace Damping.LogWeights

/-- The shift `b` allows monotonicity down to the first positive frequency. -/
def criticalWeight (σ p b x : ℝ) : ℝ := x ^ (1 - 2 * σ) / (b + log x) ^ p

theorem criticalWeight_mono {σ p b : ℝ} (hσ : σ ≤ 1/4) (hb : 0 < b)
    (hp : p ≤ (1 - 2 * σ) * b) :
    MonotoneOn (criticalWeight σ p b) (Ici 1) := by
  have hpos : ∀ x : ℝ, 1 ≤ x → 0 < b + log x :=
    fun _ hx => add_pos_of_pos_of_nonneg hb (Real.log_nonneg hx)
  have hm := log_power_mono (a := 1 - 2 * σ) (c := -p) zero_lt_one hpos
    (fun x hx => by
      have ha : 0 ≤ 1 - 2 * σ := by linarith
      linarith only [hp, mul_nonneg ha (Real.log_nonneg hx)])
  intro x hx y hy hxy
  simpa only [criticalWeight, Real.rpow_neg (hpos x hx).le, Real.rpow_neg (hpos y hy).le,
    div_eq_mul_inv] using hm hx hy hxy

/-- The logarithmic exponent one gives divergence. The shift restriction
is exactly the sign condition on the logarithmic derivative at frequency one. -/
theorem criticalWeight_dini_iff {δ σ p b : ℝ}
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hb : 0 < b) (hp : p ≤ (1 - 2 * σ) * b) :
    IntegrableOn (fun x => (1 + Powers.power δ σ x) *
      (criticalWeight σ p b x + Powers.power δ σ x) / x ^ 2) (Ioi 1) ↔ 1 < p := by
  have hpos : ∀ x ≥ 1, 0 ≤ criticalWeight σ p b x := by
    intro x hx
    exact div_nonneg (rpow_nonneg (zero_le_one.trans hx) _)
      (rpow_nonneg (add_nonneg hb.le (log_nonneg hx)) _)
  rw [Powers.subcritical_iff hδ hσ hlt (criticalWeight_mono hlt.le hb hp) hpos]
  have hk := integrable_log_kernel_iff (a := -p) (b := b) zero_lt_one (by simpa using hb)
  refine Iff.trans (integrableOn_congr_fun ?_ measurableSet_Ioi) (hk.trans neg_lt_neg_iff)
  intro x hx
  have hx1 := mem_Ioi.mp hx
  have hx0 := zero_lt_one.trans hx1
  dsimp only [criticalWeight]
  rw [div_mul_eq_mul_div, ← rpow_add hx0, show 1 - 2 * σ + (2 * σ - 2) = -1 by ring,
    rpow_neg_one, rpow_neg (add_nonneg hb.le (log_nonneg hx1.le)), div_eq_mul_inv]

/-- One family valid for all real logarithmic powers. The shift is exactly
4 for `p = 1` and `p = 2`. -/
theorem shifted_critical_dini_iff {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hlt : σ < 1/4) (p : ℝ) :
    IntegrableOn (fun x => (1 + Powers.power δ σ x) *
      (criticalWeight σ p (max 4 (2 * p)) x + Powers.power δ σ x) / x ^ 2)
      (Ioi 1) ↔ 1 < p := by
  have hb : 0 < max 4 (2 * p) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact criticalWeight_dini_iff hδ hσ hlt hb
    (by nlinarith [le_max_right (4 : ℝ) (2 * p)])

/-- A numerical normalization of the data term, with an explicit proof of
integrability before evaluating the integral. -/
theorem common_weight_mass (σ : ℝ) :
    IntegrableOn (fun x => weight σ x * x ^ (2 * σ - 2)) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), weight σ x * x ^ (2 * σ - 2)) = 1/4 := by
  have hi := weight_integrable σ
  refine ⟨hi, ?_⟩
  let F := fun x : ℝ => -(4 + log x)⁻¹
  have hd : ∀ x ∈ Ici (1 : ℝ), HasDerivAt F (weight σ x * x ^ (2 * σ - 2)) x := by
    intro x hx
    have hx0 := zero_lt_one.trans_le (mem_Ici.mp hx)
    have hl : 0 < 4 + log x := by linarith [log_nonneg (mem_Ici.mp hx)]
    rw [weight, div_mul_eq_mul_div, ← rpow_add hx0,
      show 1 - 2 * σ + (2 * σ - 2) = -1 by ring, rpow_neg_one]
    simpa only [neg_div, neg_neg] using!
      (((Real.hasDerivAt_log hx0.ne').const_add 4).inv hl.ne').neg
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa only [neg_zero] using!
      (tendsto_atTop_add_const_left _ 4 Real.tendsto_log_atTop).inv_tendsto_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  norm_num [F]

end Damping.LogWeights
