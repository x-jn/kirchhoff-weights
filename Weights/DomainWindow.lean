module

public import Weights.DomainFrequency
public import Weights.DomainCyclic

/-!
# Nontrivial spectral windows

Every positive-radius interval around a spectral frequency has a nonzero
projection. The proof uses a real continuous cutoff and covers zero and
purely continuous spectral points.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory
open scoped InnerProductSpace unitInterval

theorem resolventFrequency_continuousAt {t : I} (ht : 0 < (t : ℝ)) :
    ContinuousAt resolventFrequency t :=
  ((continuous_subtypeVal.continuousAt.inv₀ ht.ne').sub continuousAt_const).sqrt

theorem exists_resolvent_window {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ t : I, IsUnitOperator.bump (1 + w ^ 2)⁻¹ ε t ≠ 0 →
      resolventFrequency t ∈ Set.Icc (w - δ) (w + δ) := by
  have hc := resolventFrequency_continuousAt (frequencyCoordinate_pos w)
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hd : dist t (frequencyCoordinate w) < ε := by
    change dist (t : ℝ) ((1 + w ^ 2)⁻¹) < ε
    rw [Real.dist_eq]
    exact (IsUnitOperator.bump_ne_zero hε t).mp ht
  have hh := he hd
  rw [resolventFrequency_inverse hw, Real.dist_eq, abs_lt] at hh
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E} {s : Set ℝ}

theorem frequencyProjection_nonzero_of_mem (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {w : ℝ} (hw : w ∈ frequencySpectrum A) {δ : ℝ} (hδ : 0 < δ) :
    frequencyProjection hA hn (measurableSet_Icc (a := w - δ) (b := w + δ)) ≠ 0 := by
  obtain ⟨ε, hε, hs⟩ := exists_resolvent_window hw.1 hδ
  obtain ⟨x, hx⟩ := shiftedInverse_bump hA hn hw.2 hε
  have he := (shiftedInverse_unit hA hn).projection_calculus_supported
    (resolventFrequency_measurable (measurableSet_Icc (a := w - δ) (b := w + δ))) hs x
  intro hz
  unfold frequencyProjection at hz
  rw [hz] at he
  exact hx he.symm

theorem frequencyProjection_unit (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {hs : MeasurableSet s} (hp : frequencyProjection hA hn hs ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ frequencyProjection hA hn hs x = x := by
  have hx : ∃ x : E, frequencyProjection hA hn hs x ≠ 0 := by
    by_contra! h
    exact hp (ContinuousLinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  let y := frequencyProjection hA hn hs x
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [map_smul, show frequencyProjection hA hn hs y = y from
      frequencyProjection_idempotent hA hn hs x]

theorem frequencyProjection_fixed_iff (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (x : E) :
    frequencyProjection hA hn hs x = x ↔ ∀ᵐ w ∂frequencyMeasure hA hn x, w ∈ s := by
  constructor
  · intro hx
    have he := frequencyMeasure_projected hA hn hs x
    rw [hx] at he
    rw [he]
    exact ae_restrict_mem hs
  · intro hx
    let μ := (shiftedInverse_unit hA hn).scalarMeasure x
    have he := (ae_map_iff resolventFrequency_measurable.aemeasurable hs).mp hx
    have hχ : ScalarL2.chi μ (resolventFrequency_measurable hs) =
        ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const I (1 : ℝ)) := by
      apply Lp.ext
      filter_upwards [he, ScalarL2.chi_ae (μ := μ) (resolventFrequency_measurable hs),
        (ContinuousMap.const I (1 : ℝ)).coeFn_toLp (p := 2) (𝕜 := ℝ) μ]
        with t ht h1 h2
      rw [h1, h2, Set.indicator_of_mem (show t ∈ resolventFrequency ⁻¹' s from ht)]
      rfl
    dsimp only [μ] at hχ
    rw [frequencyProjection, IsUnitOperator.projection_apply, hχ, IsUnitOperator.cyclic_one]

theorem frequency_window_unit (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {w : ℝ} (hw : w ∈ frequencySpectrum A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ‖x‖ = 1 ∧
      (∀ᵐ ξ ∂frequencyMeasure hA hn x, ξ ∈ Set.Icc (w - δ) (w + δ)) := by
  obtain ⟨x, hx, hp⟩ := frequencyProjection_unit hA hn
    (frequencyProjection_nonzero_of_mem hA hn hw hδ)
  exact ⟨x, hx, (frequencyProjection_fixed_iff hA hn _ x).mp hp⟩

end Kirchhoff.Weights
