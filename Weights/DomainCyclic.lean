module

public import Weights.DomainProjection
public import Weights.DomainMultiplier

/-!
# Intertwining the cyclic L² model

Continuous functions and characteristic functions act as their pointwise
multipliers. This identifies scalar measures after spectral localization.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory
open scoped InnerProductSpace unitInterval ENNReal

namespace ScalarL2

theorem restrict_cmul {μ ν : Measure I} (h : μ ≤ ν)
    (a : C(I, ℝ)) (u : Lp ℝ 2 ν) :
    restrict h (cmul ν a u) = cmul μ a (restrict h u) := by
  apply Lp.ext
  filter_upwards [restrict_ae h (cmul ν a u), (ae_mono h) (cmul_ae a u),
    cmul_ae a (restrict h u), restrict_ae h u] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end ScalarL2

namespace IsUnitOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E} {s : Set I}

theorem cyclic_cmul (h : IsUnitOperator T) (x : E) (a : C(I, ℝ))
    (u : Lp ℝ 2 (h.scalarMeasure x)) :
    h.calculus a (h.cyclic x u) = h.cyclic x (ScalarL2.cmul (h.scalarMeasure x) a u) := by
  let μ := h.scalarMeasure x
  have hd := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  refine hd.induction_on (p := fun v => h.calculus a (h.cyclic x v) =
    h.cyclic x (ScalarL2.cmul μ a v)) u ?_ ?_
  · exact isClosed_eq ((h.calculus a).continuous.comp (h.cyclic x).continuous)
      ((h.cyclic x).continuous.comp (ScalarL2.cmul μ a).continuous)
  · intro b
    rw [ScalarL2.cmul_continuousMap]
    dsimp only [μ]
    rw [h.cyclic_continuous, h.cyclic_continuous, h.calculus_prod]

theorem projection_apply (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    h.projection hs x = h.cyclic x (ScalarL2.chi (h.scalarMeasure x) hs) := rfl

theorem calculus_projection_symm (h : IsUnitOperator T) (a : C(I, ℝ))
    (hs : MeasurableSet s) (x y : E) :
    ⟪h.calculus a (h.projection hs x), y⟫_ℝ =
      ⟪x, h.calculus a (h.projection hs y)⟫_ℝ := by
  let μ := h.scalarMeasure x + h.scalarMeasure y
  have he := h.cyclic_symm_dom x y (μ := μ)
    (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)
    (ScalarL2.cmul μ a (ScalarL2.chi μ hs))
  rw [ScalarL2.restrict_cmul, ScalarL2.restrict_cmul, ScalarL2.restrict_chi,
    ScalarL2.restrict_chi, ← h.cyclic_cmul, ← h.cyclic_cmul] at he
  exact he

theorem calculus_projection_comm (h : IsUnitOperator T) (a : C(I, ℝ))
    (hs : MeasurableSet s) (x : E) :
    h.calculus a (h.projection hs x) = h.projection hs (h.calculus a x) := by
  apply ext_inner_right ℝ
  intro y
  rw [h.calculus_projection_symm, h.projection_symm, h.calculus_symm]

theorem projection_cyclic (h : IsUnitOperator T) (x : E) (hs : MeasurableSet s)
    (u : Lp ℝ 2 (h.scalarMeasure x)) :
    h.projection hs (h.cyclic x u) = h.cyclic x (ScalarL2.cut (h.scalarMeasure x) hs u) := by
  let μ := h.scalarMeasure x
  have hd := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  refine hd.induction_on (p := fun v => h.projection hs (h.cyclic x v) =
    h.cyclic x (ScalarL2.cut μ hs v)) u ?_ ?_
  · exact isClosed_eq ((h.projection hs).continuous.comp (h.cyclic x).continuous)
      ((h.cyclic x).continuous.comp (ScalarL2.cut μ hs).continuous)
  · intro b
    rw [ScalarL2.cut_continuousMap]
    dsimp only [μ]
    rw [h.cyclic_continuous, ← h.cyclic_cmul, ← h.projection_apply,
      h.calculus_projection_comm]

theorem calculus_projection_zero (h : IsUnitOperator T) {a : C(I, ℝ)}
    (hs : MeasurableSet s) (ha : ∀ t ∈ s, a t = 0) (x : E) :
    h.calculus a (h.projection hs x) = 0 := by
  rw [h.projection_apply, h.cyclic_cmul]
  suffices ScalarL2.cmul (h.scalarMeasure x) a (ScalarL2.chi (h.scalarMeasure x) hs) = 0 by
    rw [this, map_zero]
  apply Lp.ext
  filter_upwards [ScalarL2.cmul_ae a (ScalarL2.chi (h.scalarMeasure x) hs),
    ScalarL2.chi_ae (μ := h.scalarMeasure x) hs, Lp.coeFn_zero ℝ 2 (h.scalarMeasure x)]
    with t h1 h2 h3
  rw [h1, h2, h3]
  by_cases ht : t ∈ s
  · rw [ha t ht, zero_mul]
    rfl
  · rw [Set.indicator_of_notMem ht, mul_zero]
    rfl

theorem calculus_projection_eq (h : IsUnitOperator T) {a b : C(I, ℝ)}
    (hs : MeasurableSet s) (ha : ∀ t ∈ s, a t = b t) (x : E) :
    h.calculus a (h.projection hs x) = h.calculus b (h.projection hs x) := by
  have he := h.calculus_projection_zero (a := a - b) hs (fun t ht => sub_eq_zero.mpr (ha t ht)) x
  rw [map_sub] at he
  exact sub_eq_zero.mp he

theorem projection_calculus_supported (h : IsUnitOperator T) {a : C(I, ℝ)}
    (hs : MeasurableSet s) (ha : ∀ t, a t ≠ 0 → t ∈ s) (x : E) :
    h.projection hs (h.calculus a x) = h.calculus a x := by
  have he : ScalarL2.cut (h.scalarMeasure x) hs (ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ a) =
      ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ a := by
    apply Lp.ext
    filter_upwards [ScalarL2.cut_ae hs (ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ a),
      a.coeFn_toLp (p := 2) (𝕜 := ℝ) (h.scalarMeasure x)] with t h1 h2
    rw [h1]
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, h2]
      exact (not_ne_iff.mp (mt (ha t) ht)).symm
  rw [← h.cyclic_continuous, h.projection_cyclic, he]

theorem scalarMeasure_zero_atom (h : IsUnitOperator T) (hi : Function.Injective T) (x : E) :
    h.scalarMeasure x {0} = 0 := by
  have hs : MeasurableSet ({0} : Set I) := measurableSet_singleton _
  have hz := h.calculus_projection_zero (a := coordinate) hs (by
    rintro t (rfl : t = 0)
    rfl) x
  rw [h.calculus_coordinate] at hz
  have he : h.projection hs x = 0 := hi (hz.trans (map_zero T).symm)
  rw [← measureReal_eq_zero_iff, ← h.projection_norm hs x, he, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

end IsUnitOperator

end Kirchhoff.Weights
