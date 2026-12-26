module

public import Damping.SpectralPacket
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# The actual scalar distribution on a compact spectral window

All moments use the pushforward of the scalar spectral measure of g.
For a vector localised on the interval, inclusion of the interval back
into the real line recovers the original scalar spectral measure.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open scoped ENNReal

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
  (g : H) {a b : ℝ} (hab : a ≤ b)

/-- The distribution of the interval coordinate in the vector g. -/
def packetMeasure : Measure (Icc a b) :=
  (spectralMeasure U ω g).map (projIcc a b hab)

include hω in
theorem packetMeasure_probability (hg : ‖g‖ = 1) :
    IsProbabilityMeasure (packetMeasure U ω g hab) := by
  have _ := spectralMeasure_probability U ω hω hg
  constructor
  rw [packetMeasure, Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem packetMeasure_map (hg : projection U ω hω (Icc a b) g = g) :
    (packetMeasure U ω g hab).map Subtype.val = spectralMeasure U ω g := by
  rw [packetMeasure, Measure.map_map measurable_subtypeVal continuous_projIcc.measurable]
  suffices (Subtype.val ∘ projIcc a b hab) =ᵐ[spectralMeasure U ω g] id by
    rw [Measure.map_congr this, Measure.map_id]
  filter_upwards [spectralMeasure_support U ω hω measurableSet_Icc hg] with x hx
  rw [Function.comp_apply, projIcc_of_mem hab hx]
  rfl

/-- The lift has its precise norm in the scalar spectral distribution.
There is no assumption on the size of the control measure. -/
theorem packetCLM_norm_sq (f : C(↥(Icc a b), ℝ)) :
    ‖packetCLM U ω hω g hab f‖ ^ 2 = ∫ s, (f s)^2 ∂packetMeasure U ω g hab := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal ((U g y)^2)) ν :=
    ((Lp.aestronglyMeasurable _).aemeasurable.pow_const 2).ennreal_ofReal
  have hf : Continuous (fun s => (f s)^2) := f.continuous.pow 2
  have hf' : Continuous (fun t => (f (projIcc a b hab t))^2) := hf.comp continuous_projIcc
  rw [← U.norm_map, sq_norm_l2, packetMeasure, spectralMeasure,
    integral_map_of_stronglyMeasurable continuous_projIcc.measurable hf.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hω hf'.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [packetCLM_ae U ω hω g hab f] with y hy
  rw [hy, mul_pow, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

/-- Error for any profile relative to a constant, with its exact
spectral L² cost. -/
theorem packetCLM_error_sq (f : C(↥(Icc a b), ℝ)) (x : ℝ) :
    ‖packetCLM U ω hω g hab f - x • g‖ ^ 2 =
      ∫ s, (f s - x)^2 ∂packetMeasure U ω g hab := by
  rw [← packetCLM_const U ω hω g hab, ← map_sub, packetCLM_norm_sq]
  rfl

/-- The spectral measure of a lifted profile has density f². This form
allows subsequent integration of unbounded or extended-real weights. -/
theorem spectralMeasure_packetCLM (f : C(↥(Icc a b), ℝ)) :
    spectralMeasure U ω (packetCLM U ω hω g hab f) =
      (spectralMeasure U ω g).withDensity
        (fun t => ENNReal.ofReal ((f (projIcc a b hab t))^2)) := by
  have hm : Measurable (fun t => ENNReal.ofReal ((f (projIcc a b hab t))^2)) :=
    ((f.continuous.comp continuous_projIcc).measurable.pow_const 2).ennreal_ofReal
  ext B hB
  rw [withDensity_apply _ hB, ← lintegral_indicator hB,
    moment_spectralMeasure U ω hω g (hm.indicator hB),
    spectralMeasure, Measure.map_apply hω hB, withDensity_apply _ (hω hB),
    ← lintegral_indicator (hω hB)]
  apply lintegral_congr_ae
  filter_upwards [packetCLM_ae U ω hω g hab f] with y hy
  by_cases h : ω y ∈ B
  · rw [indicator_of_mem (show y ∈ ω ⁻¹' B from h), indicator_of_mem h, hy,
      mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  · rw [indicator_of_notMem (show y ∉ ω ⁻¹' B from h), indicator_of_notMem h, mul_zero]

end Damping.Clusters
