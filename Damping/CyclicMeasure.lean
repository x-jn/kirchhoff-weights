module

public import Damping.SpectralModel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Scalar spectral measures in a multiplication representation

The frequency is that of the square root. We integrate against the
squared norm of the transformed vector. The resulting measure is finite
even if the ambient measure is not σ-finite.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Y] {ν : Measure Y} (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) (x : H)

def scalarMeasure : Measure ℝ :=
  (ν.withDensity (fun y => ENNReal.ofReal (‖U x y‖ ^ 2))).map ω

private theorem scalarMeasurable :
    AEMeasurable (fun y => ENNReal.ofReal (‖U x y‖ ^ 2)) ν :=
  (((Lp.aestronglyMeasurable (U x)).norm.aemeasurable).pow_const 2).ennreal_ofReal

theorem scalarMeasure_lintegral (hω : Measurable ω) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t, F t ∂scalarMeasure U ω x =
      ∫⁻ y, ENNReal.ofReal (‖U x y‖ ^ 2) * F (ω y) ∂ν := by
  rw [scalarMeasure, lintegral_map hF hω]
  exact lintegral_withDensity_eq_lintegral_mul₀ (scalarMeasurable U x) (hF.comp hω).aemeasurable

theorem scalarMeasure_integral (hω : Measurable ω) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ t, F t ∂scalarMeasure U ω x =
      ∫ y, ‖U x y‖ ^ 2 * F (ω y) ∂ν := by
  rw [scalarMeasure, integral_map hω.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (scalarMeasurable U x)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem scalarMeasure_univ (hω : Measurable ω) :
    scalarMeasure U ω x univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hi : Integrable (fun y => ‖U x y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have he : ‖U x‖ ^ 2 = ∫ y, ‖U x y‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := 𝕜) (U x) (U x))]
    exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq _)
  rw [scalarMeasure, Measure.map_apply hω MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← he, U.norm_map]

instance scalarMeasure_finite : IsFiniteMeasure (scalarMeasure U ω x) := by
  have hν : IsFiniteMeasure (ν.withDensity (fun y => ENNReal.ofReal (‖U x y‖ ^ 2))) := by
    have hi : Integrable (fun y => ‖U x y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  unfold scalarMeasure
  infer_instance

end Damping.Spectral
