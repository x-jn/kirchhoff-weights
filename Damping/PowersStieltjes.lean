module

public import Damping.PowersInputs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Exact Stieltjes integral for the square-root minorant

The dyadic lower sums suffice for global existence. Here the same
Stieltjes measure is also evaluated directly on every finite interval.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {δ L : ℝ}

private theorem square_preimage (a b : ℝ) :
    (fun y : ℝ => y ^ 2) ⁻¹' Ioc a b ∩ Ioi 1 = Ioc (√(max 1 a)) (√(max 1 b)) := by
  have he (y : ℝ) (hy : 1 < y) (x : ℝ) : y ≤ √(max 1 x) ↔ y^2 ≤ x := by
    rw [Real.le_sqrt' (zero_lt_one.trans hy), le_max_iff]
    simp only [(one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge, false_or]
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨⟨ha,hb⟩,hy⟩
    exact ⟨lt_of_not_ge fun h => ha.not_ge ((he y hy a).mp h), (he y hy b).mpr hb⟩
  · rintro ⟨ha,hb⟩
    have hy := (Real.one_le_sqrt.mpr (le_max_left 1 a)).trans_lt ha
    exact ⟨⟨lt_of_not_ge fun h => ha.not_ge ((he y hy a).mpr h), (he y hy b).mp hb⟩,hy⟩

/-- The Stieltjes measure of the extended minorant is the push-forward
of ordinary length on the ray by squaring, scaled by the damping factor. -/
theorem minorant_measure (hδ : 0 ≤ δ)
    (hm : MonotoneOn (fun x => δ * √x) (Ici 1))
    (hc : ContinuousOn (fun x => δ * √x) (Ici 1)) :
    (Osgood.highWeight hm hc).measure =
      ENNReal.ofReal δ • Measure.map (fun y : ℝ => y^2) (volume.restrict (Ioi 1)) := by
  have hs : Measurable (fun y : ℝ => y^2) := measurable_id.pow_const _
  apply Measure.ext_of_Ioc
  intro a b _
  rw [StieltjesFunction.measure_Ioc, smul_apply, smul_eq_mul,
    Measure.map_apply hs measurableSet_Ioc, Measure.restrict_apply (hs measurableSet_Ioc),
    square_preimage, Real.volume_Ioc, ← ENNReal.ofReal_mul hδ, mul_sub]
  rfl

private theorem linfrac_integral (hL : 1 ≤ L) :
    (∫ y in Ioc 1 L, (1 + δ*y) / y^2) = 1 - 1/L + δ*log L := by
  let F := fun y : ℝ => -y⁻¹ + δ*log y
  have hd : ∀ y ∈ uIcc (1 : ℝ) L, HasDerivAt F ((1 + δ*y) / y^2) y := by
    rw [uIcc_of_le hL]
    intro y hy
    have hy0 := zero_lt_one.trans_le hy.1
    have h := ((hasDerivAt_id' y).inv hy0.ne').neg.add
      ((Real.hasDerivAt_log hy0.ne').const_mul δ)
    convert h using 1
    field_simp
  have hc : ContinuousOn (fun y : ℝ => (1 + δ*y) / y^2) (uIcc 1 L) := by
    rw [uIcc_of_le hL]
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero 2 (zero_lt_one.trans_le hy.1).ne')
  rw [← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [F, inv_one, log_one, mul_zero, add_zero, one_div]
  ring

/-- Exact value, including both endpoints of the power-damping range. -/
theorem minorant_integral (hδ : 0 ≤ δ) (hL : 1 ≤ L)
    (hm : MonotoneOn (fun x => δ * √x) (Ici 1))
    (hc : ContinuousOn (fun x => δ * √x) (Ici 1)) :
    (∫ x in Ioc 1 L, 1 / Osgood.running (fun t => δ * √t) x
      ∂(Osgood.highWeight hm hc).measure) =
      δ * (1 - 1 / √L) + δ^2 / 2 * log L := by
  have hs : Measurable (fun y : ℝ => y^2) := measurable_id.pow_const _
  have hf : Measurable (fun x : ℝ => (1 + δ*√x) / x) :=
    (measurable_const.add (measurable_const.mul Real.continuous_sqrt.measurable)).div measurable_id
  calc
    _ = ∫ x in Ioc 1 L, (1 + δ*√x) / x ∂(Osgood.highWeight hm hc).measure := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have he : Osgood.running (fun t => δ * √t) x = x / (1 + δ*√x) :=
        (minorant_cutoff_max hδ hx.1.le).csSup_eq
      dsimp only
      rw [he, one_div, inv_div]
    _ = δ * ∫ y in Ioc 1 (√L), (1 + δ*y) / y^2 := by
      rw [minorant_measure hδ hm hc, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal hδ, smul_eq_mul,
        setIntegral_map measurableSet_Ioc hf.aestronglyMeasurable hs.aemeasurable,
        Measure.restrict_restrict (hs measurableSet_Ioc), square_preimage,
        max_self, sqrt_one, max_eq_right hL]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [Real.sqrt_sq (zero_le_one.trans hy.1.le)]
    _ = _ := by
      rw [linfrac_integral (Real.one_le_sqrt.mpr hL), Real.log_sqrt (zero_le_one.trans hL)]
      ring

theorem minorant_log_bound (hδ : 0 ≤ δ) (hL : 1 ≤ L)
    (hm : MonotoneOn (fun x => δ * √x) (Ici 1))
    (hc : ContinuousOn (fun x => δ * √x) (Ici 1)) :
    δ^2 / 2 * log L ≤
      ∫ x in Ioc 1 L, 1 / Osgood.running (fun t => δ * √t) x
        ∂(Osgood.highWeight hm hc).measure := by
  rw [minorant_integral hδ hL hm hc]
  exact le_add_of_nonneg_left (mul_nonneg hδ (sub_nonneg.mpr
    (one_div_le_one_div_of_le one_pos (Real.one_le_sqrt.mpr hL) |>.trans (by norm_num))))

end Damping.Powers
