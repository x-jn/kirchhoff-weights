module

public import Damping.EnergyIntegrable

@[expose] public section

/-!
# Spectral form of the full dissipation estimate

At each time the derivative of the cross term pays for the high-frequency
displacement. This estimate will be integrated before taking any time limit.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y}
  {ω g : Y → ℝ} {u v : Y → E} {G μ c : ℝ}

variable (h : Local.InDomain ν ω u v) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
  (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
  (hgG : ∀ y, g y ≤ G * (1 + ω y))

include h hω hmω hg hmg hG hgG

theorem integrableOn_cross :
    IntegrableOn (fun y => g y / ω y * ⟪ω y • u y, v y⟫) {y | 1 ≤ ω y} ν := by
  have hmeas : AEStronglyMeasurable (fun y => g y / ω y * ⟪ω y • u y, v y⟫) ν :=
    (hmg.div hmω).aestronglyMeasurable.mul (measurable_mixed h hmω)
  refine (((integrable_sum h hω hmω).const_mul (2 * G)).mono_measure
    (Measure.restrict_le_self (s := {y | 1 ≤ ω y}))).mono' hmeas.restrict ?_
  filter_upwards [ae_high ν hmω] with y hy
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hg y) (hω y))]
  exact mul_le_mul (Modal.ratio_bound hy hG (hgG y)) (abs_inner_le_sum _ _)
    (abs_nonneg _) (by positivity)

theorem abs_cross_le :
    |cross ν ω g u v| ≤
      2 * G * ((∫ y, ‖v y‖ ^ 2 ∂ν) + Local.strain ν ω u) := by
  have hq := integrableOn_cross h hω hmω hg hmg hG hgG
  have hx := (integrable_energy h hω hmω 1).const_mul (2 * G)
  have hpos : ∀ y, 0 ≤ 2 * G * Modal.energy 1 (ω y • u y) (v y) :=
    fun y => mul_nonneg (by positivity) (Modal.energy_nonneg zero_le_one _ _)
  have hb : (∫ y in {y | 1 ≤ ω y}, |g y / ω y * ⟪ω y • u y, v y⟫| ∂ν) ≤
      ∫ y in {y | 1 ≤ ω y}, 2 * G * Modal.energy 1 (ω y • u y) (v y) ∂ν := by
    apply integral_mono_ae (Integrable.abs hq) hx.integrableOn
    filter_upwards [ae_high ν hmω] with y hy
    simp only [abs_mul, abs_of_nonneg (div_nonneg (hg y) (hω y)), Modal.energy, one_mul]
    apply mul_le_mul (Modal.ratio_bound hy hG (hgG y)) _ (abs_nonneg _) (by positivity)
    rw [add_comm]
    exact abs_inner_le_sum _ _
  apply le_trans abs_integral_le_integral_abs
  refine hb.trans ((setIntegral_le_integral hx (Eventually.of_forall hpos)).trans ?_)
  rw [integral_const_mul, integral_energy h hω hmω, one_mul]

theorem integrableOn_crossSlope (c : ℝ) :
    IntegrableOn (fun y => Modal.crossSlope (g y) (g y / ω y) c (ω y • u y) (v y))
      {y | 1 ≤ ω y} ν := by
  have hv := integrable_gvsq h hg hmg hgG
  have hx := integrable_gxsq h hmω hg hmg hgG
  have hmixed : AEStronglyMeasurable
      (fun y => 2 * g y * (g y / ω y) * ⟪ω y • u y, v y⟫) ν :=
    ((aestronglyMeasurable_const.mul hmg.aestronglyMeasurable).mul
      (hmg.div hmω).aestronglyMeasurable).mul (measurable_mixed h hmω)
  have hproduct : IntegrableOn (fun y => 2 * g y * (g y / ω y) * ⟪ω y • u y, v y⟫)
      {y | 1 ≤ ω y} ν := by
    refine (((hx.add hv).const_mul (4 * G)).mono_measure
      (Measure.restrict_le_self (s := {y | 1 ≤ ω y}))).mono' hmixed.restrict ?_
    filter_upwards [ae_high ν hmω] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg y), abs_of_nonneg
      (div_nonneg (hg y) (hω y)), abs_of_pos (by norm_num : (0 : ℝ) < 2), Pi.add_apply]
    have hbound := mul_le_mul (Modal.ratio_bound hy hG (hgG y))
      (abs_inner_le_sum (ω y • u y) (v y)) (abs_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hbound (hg y)]
  refine (Integrable.sub ((hv.sub (hx.const_mul c)).integrableOn) hproduct).congr
    (Eventually.of_forall fun y => ?_)
  dsimp only [Modal.crossSlope, Pi.sub_apply]
  ring

theorem dissipation_le (hμ : 0 < μ) (hc : μ ≤ c) :
    dissipation ν ω g c u v ≤ (3 + 4 * (2 * G) ^ 2 / μ) * (∫ y, g y * ‖v y‖ ^ 2 ∂ν) -
      2 * (∫ y in {y | 1 ≤ ω y},
        Modal.crossSlope (g y) (g y / ω y) c (ω y • u y) (v y) ∂ν) := by
  have hq := integrableOn_crossSlope h hω hmω hg hmg hG hgG c
  have hv := integrable_gvsq h hg hmg hgG
  have hx := integrable_genergy h hmω hg hmg hgG c
  have hcut := setIntegral_le_integral (s := {y | 1 ≤ ω y}) hv
    (Eventually.of_forall fun y => mul_nonneg (hg y) (sq_nonneg _))
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hcut (by positivity)) le_rfl)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hv.const_mul _).integrableOn) (Integrable.const_mul hq _)]
  apply integral_mono_ae hx.integrableOn
    (Integrable.sub (hv.const_mul _).integrableOn (Integrable.const_mul hq _))
  filter_upwards [ae_high ν hmω] with y hy
  exact Modal.full_dissipation_le hμ hc (hg y) (div_nonneg (hg y) (hω y))
    (Modal.ratio_bound hy hG (hgG y)) _ _

end Damping.Energy
