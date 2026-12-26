module

public import Weights.DCAssociatedSeries
public import Weights.DCLogIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# Integral test for the associated function

We first compute a nonnegative integral on the positive ray by Tonelli.
Doing so allows either side to be infinite. The test on `[1,∞)` follows
because the associated function vanishes near zero. A positive dilation
is allowed throughout.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped ENNReal

variable {M : ℕ → ℝ} {b t : ℝ}

private def dcTerm (M : ℕ → ℝ) (b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (Real.log (t / (dcRatio M k / b))) / t^2

private theorem dcTerm_nonneg (M : ℕ → ℝ) (b : ℝ) (k : ℕ) (t : ℝ) :
    0 ≤ dcTerm M b k t :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

private theorem dcTerm_measurable (hp : ∀ k, 0 < M k) (hb : 0 < b) (k : ℕ) :
    AEStronglyMeasurable (dcTerm M b k) (volume.restrict (Ioi 0)) :=
  (dc_log_integrable (div_pos (dcRatio_pos hp k) hb)).1

variable (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hc : ∀ k, M (k+1)^2 ≤ M k * M (k+2))
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)

include h0 hp hc hg

private theorem hasSum_dcTerm (hb : 0 < b) (ht : 0 < t) :
    HasSum (fun k => dcTerm M b k t) (psi M (b*t) / t^2) := by
  simpa only [dcTerm, div_div_eq_mul_div, mul_comm t b] using
    (hasSum_log_dcRatio h0 hp hc hg (mul_pos hb ht)).div_const (t^2)

/-- Measurability is independent of the convergence assumption in the test. -/
theorem psi_scaled_div_sq_aestronglyMeasurable (hb : 0 < b) :
    AEStronglyMeasurable (fun t => psi M (b*t) / t^2)
      (volume.restrict (Ioi (0:ℝ))) := by
  have hm : AEStronglyMeasurable (fun t => ∑' k, dcTerm M b k t)
      (volume.restrict (Ioi (0:ℝ))) := AEStronglyMeasurable.tsum (dcTerm_measurable hp hb)
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hasSum_dcTerm h0 hp hc hg hb ht).tsum_eq

/-- Exact nonnegative integral formula, including the divergent case. -/
theorem psi_scaled_lintegral (hb : 0 < b) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (psi M (b*t) / t^2)) =
      ∑' k : ℕ, ENNReal.ofReal (b * (M k / M (k+1))) := by
  have hm (k : ℕ) : AEMeasurable (fun t => ENNReal.ofReal (dcTerm M b k t))
      (volume.restrict (Ioi 0)) :=
    (dcTerm_measurable hp hb k).aemeasurable.ennreal_ofReal
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∑' k, ENNReal.ofReal (dcTerm M b k t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hs := hasSum_dcTerm h0 hp hc hg hb ht
      change ENNReal.ofReal (psi M (b*t) / t^2) = ∑' k, ENNReal.ofReal (dcTerm M b k t)
      rw [← hs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => dcTerm_nonneg M b k t) hs.summable
    _ = ∑' k, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (dcTerm M b k t) := lintegral_tsum hm
    _ = _ := by
      refine tsum_congr (fun k => ?_)
      unfold dcTerm
      rw [dc_log_lintegral (div_pos (dcRatio_pos hp k) hb), div_div_eq_mul_div,
        one_mul, dcRatio, div_div_eq_mul_div, ← mul_div_assoc]

theorem psi_lintegral :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (psi M t / t^2)) =
      ∑' k : ℕ, ENNReal.ofReal (M k / M (k+1)) := by
  simpa only [one_mul] using psi_scaled_lintegral h0 hp hc hg zero_lt_one

/-- Integrability on the part discarded by the threshold integral. The
quotient giving the vanishing interval is positive but may be below one. -/
theorem psi_scaled_integrable_low (hb : 0 < b) :
    IntegrableOn (fun t => psi M (b*t) / t^2) (Ioc (0:ℝ) 1) := by
  let a := dcRatio M 0 / b
  have ha : 0 < a := div_pos (dcRatio_pos hp 0) hb
  have hi : IntegrableOn (fun _ => psi M b / a^2) (Ioc (0:ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine Integrable.mono' hi
    ((psi_scaled_div_sq_aestronglyMeasurable h0 hp hc hg hb).mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hbt := mul_pos hb ht.1
  have hn := psi_nonneg h0 hp hg hbt
  change ‖psi M (b*t) / t^2‖ ≤ psi M b / a^2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (sq_nonneg _))]
  rcases le_total t a with hta | hat
  · have hzero : b*t ≤ dcRatio M 0 := by
      rw [mul_comm]
      exact (le_div_iff₀ hb).mp hta
    rw [psi_eq_zero_of_le_dcRatio h0 hp hc hg hbt hzero, zero_div]
    exact div_nonneg (psi_nonneg h0 hp hg hb) (sq_nonneg _)
  · have hle : b*t ≤ b := mul_le_of_le_one_right hb.le ht.2
    have hpsi := psi_monotoneOn hp hg (show b*t ∈ Ioi 0 from hbt)
      (show b ∈ Ioi 0 from hb) hle
    exact div_le_div₀ (psi_nonneg h0 hp hg hb) hpsi (pow_pos ha 2)
      (pow_le_pow_left₀ ha.le hat 2)

/-- The Denjoy–Carleman integral test, valid at every fixed positive scale. -/
theorem psi_scaled_integrable_iff (hb : 0 < b) :
    IntegrableOn (fun t => psi M (b*t) / t^2) (Ici (1:ℝ)) ↔
      Summable (fun k : ℕ => M k / M (k+1)) := by
  have he : IntegrableOn (fun t => psi M (b*t) / t^2) (Ici (1:ℝ)) ↔
      IntegrableOn (fun t => psi M (b*t) / t^2) (Ioi (0:ℝ)) := by
    constructor
    · intro hi
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (psi_scaled_integrable_low h0 hp hc hg hb).union (hi.mono_set Ioi_subset_Ici_self)
    · exact fun hi => hi.mono_set (Ici_subset_Ioi.mpr zero_lt_one)
  rw [he]
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] (fun t => psi M (b*t) / t^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (psi_nonneg h0 hp hg (mul_pos hb ht)) (sq_nonneg _)
  have hf := hasFiniteIntegral_iff_ofReal hn
  rw [psi_scaled_lintegral h0 hp hc hg hb] at hf
  constructor
  · intro hi
    have hs := ENNReal.summable_toReal (hf.mp hi.2).ne
    refine (hs.div_const b).congr (fun k => ?_)
    rw [ENNReal.toReal_ofReal (mul_nonneg hb.le (div_pos (hp k) (hp (k+1))).le),
      mul_div_cancel_left₀ _ hb.ne']
  · intro hs
    exact ⟨psi_scaled_div_sq_aestronglyMeasurable h0 hp hc hg hb,
      hf.mpr (hs.mul_left b).tsum_ofReal_lt_top⟩

/-- No growth-ratio condition other than log convexity is used. -/
theorem psi_integrable_iff :
    IntegrableOn (fun t => psi M t / t^2) (Ici (1:ℝ)) ↔
      Summable (fun k : ℕ => M k / M (k+1)) := by
  simpa only [one_mul] using psi_scaled_integrable_iff h0 hp hc hg zero_lt_one

end Kirchhoff.Weights
