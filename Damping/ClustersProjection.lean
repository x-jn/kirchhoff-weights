module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Localised vectors in a real multiplication model

The control measure is arbitrary. The scalar spectral measure of x is
the pushforward, by the frequency, of the squared transform of x.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cut a square-integrable vector down to a measurable set. -/
def cut (B : Set Y) (hB : MeasurableSet B) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  ((Lp.memLp f).indicator hB.nullMeasurableSet).toLp _

theorem cut_ae (B : Set Y) (hB : MeasurableSet B) (f : Lp ℝ 2 ν) :
    ⇑(cut B hB f) =ᵐ[ν] B.indicator f :=
  MemLp.coeFn_toLp _

def cutLinear (B : Set Y) (hB : MeasurableSet B) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν where
  toFun := cut B hB
  map_add' f g := by
    apply Lp.ext
    filter_upwards [cut_ae B hB (f+g), cut_ae B hB f, cut_ae B hB g,
      Lp.coeFn_add f g, Lp.coeFn_add (cut B hB f) (cut B hB g)] with y h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h1, h2, h3]
    by_cases h : y ∈ B
    · simpa only [indicator_of_mem h, Pi.add_apply] using h4
    · simp [h]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [cut_ae B hB (c • f), cut_ae B hB f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (cut B hB f)] with y h1 h2 h3 h4
    by_cases h : y ∈ B <;> simp [h1,h2,h3,h4,h]

def cutCLM (B : Set Y) (hB : MeasurableSet B) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (cutLinear B hB).mkContinuous 1 (fun f => by
    rw [one_mul]
    change ‖cut B hB f‖ ≤ ‖f‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae B hB f] with y hy
    by_cases h : y ∈ B <;> simp [hy,h])

variable (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)

/-- A Borel spectral projection in the multiplication representation.
The value on a nonmeasurable set is immaterial. -/
def projection (hω : Measurable ω) (B : Set ℝ) : H →L[ℝ] H := by
  classical
  exact if hB : MeasurableSet B then
    U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((cutCLM (ω ⁻¹' B) (hω hB)).comp U.toLinearIsometry.toContinuousLinearMap)
  else 0

theorem projection_ae (hω : Measurable ω) {B : Set ℝ} (hB : MeasurableSet B) (v : H) :
    ⇑(U (projection U ω hω B v)) =ᵐ[ν] (ω ⁻¹' B).indicator (U v) := by
  unfold projection
  rw [dite_eq_left hB]
  change ⇑(U (U.symm (cut (ω ⁻¹' B) (hω hB) (U v)))) =ᵐ[ν] (ω ⁻¹' B).indicator (U v)
  rw [U.apply_symm_apply]
  exact cut_ae _ _ _

theorem projection_on_interval (hω : Measurable ω) (a b : ℝ) (v : H) :
    ∀ᵐ y ∂ν, ω y ∈ Icc a b → U (projection U ω hω (Icc a b) v) y = U v y := by
  filter_upwards [projection_ae U ω hω (B := Icc a b) isClosed_Icc.measurableSet v]
    with y hy h
  exact hy.trans (Set.indicator_of_mem (show y ∈ ω ⁻¹' Icc a b from h) _)

theorem projection_univ (hω : Measurable ω) (v : H) :
    projection U ω hω univ v = v := by
  apply U.injective
  apply Lp.ext
  simpa using projection_ae U ω hω MeasurableSet.univ v

theorem projection_idem (hω : Measurable ω) (B : Set ℝ) (hB : MeasurableSet B) (v : H) :
    projection U ω hω B (projection U ω hω B v) = projection U ω hω B v := by
  apply U.injective
  apply Lp.ext
  filter_upwards [projection_ae U ω hω hB (projection U ω hω B v),
    projection_ae U ω hω hB v] with y h1 h2
  by_cases h : ω y ∈ B <;> simp [h1, h2, h]

theorem fixed_ae_zero (hω : Measurable ω) {B : Set ℝ} (hB : MeasurableSet B)
    {v : H} (hv : projection U ω hω B v = v) :
    ∀ᵐ y ∂ν, ω y ∉ B → U v y = 0 := by
  have ha := projection_ae U ω hω hB v
  rw [hv] at ha
  filter_upwards [ha] with y hy h
  exact hy.trans (Set.indicator_of_notMem (show y ∉ ω ⁻¹' B from h) _)

theorem orthogonal_of_disjoint (hω : Measurable ω) {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C)
    {v w : H} (hv : projection U ω hω B v = v) (hw : projection U ω hω C w = w) :
    inner ℝ v w = 0 := by
  rw [← U.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [fixed_ae_zero U ω hω hB hv, fixed_ae_zero U ω hω hC hw] with y h1 h2
  change ⟪U v y, U w y⟫_ℝ = 0
  by_cases hb : ω y ∈ B
  · rw [h2 (Set.disjoint_left.mp hd hb), inner_zero_right]
  · rw [h1 hb, inner_zero_left]

/-- The spectral measure of a vector in the frequency variable. -/
def spectralMeasure (v : H) : Measure ℝ :=
  (ν.withDensity (fun y => ENNReal.ofReal ((U v y)^2))).map ω

theorem sq_norm_l2 (f : Lp ℝ 2 ν) : ‖f‖^2 = ∫ y, (f y)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem spectralMeasure_apply (hω : Measurable ω) {B : Set ℝ}
    (hB : MeasurableSet B) (v : H) :
    spectralMeasure U ω v B = ENNReal.ofReal (‖projection U ω hω B v‖^2) := by
  rw [spectralMeasure, Measure.map_apply hω hB, withDensity_apply _ (hω hB),
    ← U.norm_map (projection U ω hω B v), sq_norm_l2,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp _).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _),
    ← lintegral_indicator (hω hB)]
  apply lintegral_congr_ae
  filter_upwards [projection_ae U ω hω hB v] with y hy
  by_cases h : ω y ∈ B <;> simp [hy,h]

theorem spectralMeasure_probability (hω : Measurable ω) {v : H} (hv : ‖v‖ = 1) :
    IsProbabilityMeasure (spectralMeasure U ω v) := by
  constructor
  rw [spectralMeasure_apply U ω hω MeasurableSet.univ, projection_univ, hv]
  simp

theorem spectralMeasure_support (hω : Measurable ω) {B : Set ℝ}
    (hB : MeasurableSet B) {v : H} (hv : projection U ω hω B v = v) :
    ∀ᵐ t ∂spectralMeasure U ω v, t ∈ B := by
  have hz : projection U ω hω Bᶜ v = 0 := by
    apply U.injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [projection_ae U ω hω hB.compl v, fixed_ae_zero U ω hω hB hv,
      Lp.coeFn_zero ℝ 2 ν] with y hy h hz
    rw [hz, Pi.zero_apply]
    by_cases hm : ω y ∈ B
    · simp [hy, hm]
    · simp [hy, hm, h hm]
  rw [ae_iff]
  change spectralMeasure U ω v Bᶜ = 0
  rw [spectralMeasure_apply U ω hω hB.compl, hz]
  simp

/-- Integration in the scalar spectral measure in a form that works for
infinite moments and without any σ-finiteness assumption on ν. -/
theorem moment_spectralMeasure (hω : Measurable ω) (v : H)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂spectralMeasure U ω v =
      ∫⁻ y, ENNReal.ofReal ((U v y)^2) * f (ω y) ∂ν := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal ((U v y)^2)) ν :=
    ((Lp.aestronglyMeasurable _).aemeasurable.pow_const 2).ennreal_ofReal
  rw [spectralMeasure, lintegral_map hf hω]
  exact lintegral_withDensity_eq_lintegral_mul₀ hm (hf.comp hω).aemeasurable

end Damping.Clusters
