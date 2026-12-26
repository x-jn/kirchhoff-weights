module

public import Damping.LogWeightsGevrey
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# Common-weight implication on a spectral measure space

The low-frequency subspace can have infinite multiplicity, including an
atom at zero. Only the ordinary square-integrability of the data is used
there. The weighted estimate is needed solely on the high-frequency set.
-/

noncomputable section

open Real Set Filter MeasureTheory

namespace Damping.LogWeights

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  {ν : Measure Y} {ω f : Y → ℝ} {σ s r : ℝ}

/-- Transfer a single weighted tail estimate to all supercritical Gevrey
exponents and radii. A nonnegative density covers scalar spectral measures
as well as vector-valued fibres. -/
theorem supercritical_integrable (hσ : σ ≤ 1 / 4) (hm : Measurable ω)
    (hω : ∀ᵐ y ∂ν, 0 ≤ ω y)
    (hi : Integrable f ν) (hn : ∀ᵐ y ∂ν, 0 ≤ f y)
    (hh : IntegrableOn (fun y => exp (weight σ (ω y)) * ω y * f y)
      {y | 1 ≤ ω y} ν)
    (hs : 1 / (1 - 2 * σ) < s) (hr : 0 < r) :
    Integrable (fun y => exp (2 * r * ω y ^ (1 / s)) * f y) ν := by
  have hs0 := (one_div_pos.mpr (by linarith : 0 < 1 - 2 * σ)).trans hs
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((supercritical_eventually hσ hs hr).and (eventually_ge_atTop 1))
  have hmeas : Measurable (fun y => exp (2 * r * ω y ^ (1 / s))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hm.pow_const (1 / s)))
  have htail := hh.integrable_indicator (measurableSet_le measurable_const hm)
  refine Integrable.mono_nonneg ((hi.const_mul (exp (2 * r * R ^ (1 / s)))).add htail)
    (hmeas.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (hn.mono fun _ hy => mul_nonneg (exp_pos _).le hy) ?_
  filter_upwards [hω, hn] with y hy hfy
  simp only [Pi.add_apply]
  rcases le_total R (ω y) with hhigh | hlow
  · obtain ⟨hdom,hh1⟩ := hR _ hhigh
    rw [Set.indicator_of_mem (show y ∈ {y | 1 ≤ ω y} from hh1)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr hdom).trans (le_mul_of_one_le_right (exp_pos _).le hh1)) hfy
  · refine le_add_of_le_of_nonneg ?_ ?_
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hy hlow (by positivity)) (by positivity))) hfy
    · by_cases hmem : y ∈ {y | 1 ≤ ω y}
      · rw [Set.indicator_of_mem hmem]
        positivity
      · rw [Set.indicator_of_notMem hmem]

/-- For the same pair of spectral data, (eq:data) at `Θ = q = 1` implies
membership of both components at every larger Gevrey order and every radius. -/
theorem supercritical_spectral {u₀ v₀ : Y → E} (hσ : σ ≤ 1 / 4) (hm : Measurable ω)
    (hω : ∀ᵐ y ∂ν, 0 ≤ ω y) (hu : MemLp u₀ 2 ν) (hv : MemLp v₀ 2 ν)
    (hh : IntegrableOn (fun y =>
      exp (weight σ (ω y)) * ω y * (‖u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    ∀ s : ℝ, 1 / (1 - 2 * σ) < s → ∀ r : ℝ, 0 < r →
      Integrable (fun y => exp (2 * r * ω y ^ (1 / s)) * ‖u₀ y‖ ^ 2) ν ∧
      Integrable (fun y => exp (2 * r * ω y ^ (1 / s)) * ‖v₀ y‖ ^ 2) ν := by
  intro s hs r hr
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hvi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hmeas : Measurable (fun y => exp (2 * r * ω y ^ (1 / s))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hm.pow_const (1 / s)))
  have ht := supercritical_integrable hσ hm hω (hui.add hvi)
    (Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) hh hs hr
  constructor
  · exact Integrable.mono_nonneg ht (hmeas.aestronglyMeasurable.mul hui.aestronglyMeasurable)
      (Eventually.of_forall (fun _ => by positivity))
      (Eventually.of_forall (fun _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) (exp_pos _).le))
  · exact Integrable.mono_nonneg ht (hmeas.aestronglyMeasurable.mul hvi.aestronglyMeasurable)
      (Eventually.of_forall (fun _ => by positivity))
      (Eventually.of_forall (fun _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) (exp_pos _).le))

end Damping.LogWeights
