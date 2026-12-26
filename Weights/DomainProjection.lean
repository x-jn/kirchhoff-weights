module

public import Weights.DomainMeasure
public import Weights.DomainLtwo

/-!
# Real spectral projections

The projection of x is the image of the characteristic function under
the scalar cyclic isometry at x. Using one dominating measure for x and y
proves symmetry, hence linearity of this prescription in x. The resulting
orthogonal projections multiply by intersection.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.IsUnitOperator

open MeasureTheory
open scoped InnerProductSpace unitInterval ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}
variable {s t : Set I}

theorem cyclic_symm_dom (h : IsUnitOperator T) (x y : E) {μ : Measure I}
    [IsFiniteMeasure μ] (hx : h.scalarMeasure x ≤ μ) (hy : h.scalarMeasure y ≤ μ)
    (v : Lp ℝ 2 μ) :
    ⟪h.cyclic x (ScalarL2.restrict hx v), y⟫_ℝ =
      ⟪x, h.cyclic y (ScalarL2.restrict hy v)⟫_ℝ := by
  have hd := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  refine hd.induction_on
    (p := fun u => ⟪h.cyclic x (ScalarL2.restrict hx u), y⟫_ℝ =
      ⟪x, h.cyclic y (ScalarL2.restrict hy u)⟫_ℝ) v ?_ ?_
  · have hc := (h.cyclic x).continuous.comp (ScalarL2.restrict_continuous hx)
    have hc' := (h.cyclic y).continuous.comp (ScalarL2.restrict_continuous hy)
    exact isClosed_eq (hc.inner continuous_const) (continuous_const.inner hc')
  · intro f
    rw [ScalarL2.restrict_continuousMap, ScalarL2.restrict_continuousMap,
      h.cyclic_continuous, h.cyclic_continuous, h.calculus_symm]

theorem cyclic_symm (h : IsUnitOperator T) (x y : E) {f : I → ℝ}
    (hx : MemLp f 2 (h.scalarMeasure x)) (hy : MemLp f 2 (h.scalarMeasure y)) :
    ⟪h.cyclic x (hx.toLp f), y⟫_ℝ = ⟪x, h.cyclic y (hy.toLp f)⟫_ℝ := by
  let μ := h.scalarMeasure x + h.scalarMeasure y
  have hμ : MemLp f 2 μ := hx.add_measure hy
  have he := h.cyclic_symm_dom x y (μ := μ)
    (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl) (hμ.toLp f)
  rwa [ScalarL2.restrict_toLp _ hμ hx, ScalarL2.restrict_toLp _ hμ hy] at he

/-- A characteristic function applied to a single vector. -/
def projected (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) : E :=
  h.cyclic x (ScalarL2.chi (h.scalarMeasure x) hs)

theorem projected_symm (h : IsUnitOperator T) (hs : MeasurableSet s) (x y : E) :
    ⟪h.projected hs x, y⟫_ℝ = ⟪x, h.projected hs y⟫_ℝ := by
  let μ := h.scalarMeasure x + h.scalarMeasure y
  have he := h.cyclic_symm_dom x y (μ := μ)
    (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl) (ScalarL2.chi μ hs)
  rwa [ScalarL2.restrict_chi, ScalarL2.restrict_chi] at he

theorem projected_inner (h : IsUnitOperator T) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (x : E) :
    ⟪h.projected hs x, h.projected ht x⟫_ℝ = (h.scalarMeasure x).real (s ∩ t) := by
  rw [projected, projected, LinearIsometry.inner_map_map, ScalarL2.chi_inner]

theorem projected_norm (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    ‖h.projected hs x‖ ^ 2 = (h.scalarMeasure x).real s := by
  rw [← real_inner_self_eq_norm_sq, h.projected_inner hs hs, Set.inter_self]

theorem projected_univ (h : IsUnitOperator T) (x : E) : h.projected MeasurableSet.univ x = x := by
  rw [projected, ScalarL2.chi_univ, h.cyclic_one]

theorem projected_bound (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    ‖h.projected hs x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h.projected_norm, ← h.scalarMeasure_univ]
  exact measureReal_mono (Set.subset_univ _)

def projectionLinear (h : IsUnitOperator T) (hs : MeasurableSet s) : E →ₗ[ℝ] E where
  toFun := h.projected hs
  map_add' x y := by
    apply ext_inner_right ℝ
    intro z
    rw [h.projected_symm, inner_add_left, inner_add_left, h.projected_symm, h.projected_symm]
  map_smul' a x := by
    apply ext_inner_right ℝ
    intro z
    rw [h.projected_symm, real_inner_smul_left, real_inner_smul_left, h.projected_symm]
    rfl

/-- Orthogonal spectral projection of a real positive contraction. -/
def projection (h : IsUnitOperator T) (hs : MeasurableSet s) : E →L[ℝ] E :=
  (h.projectionLinear hs).mkContinuous 1 fun x => by
    rw [one_mul]
    exact h.projected_bound hs x

theorem projection_symm (h : IsUnitOperator T) (hs : MeasurableSet s) (x y : E) :
    ⟪h.projection hs x, y⟫_ℝ = ⟪x, h.projection hs y⟫_ℝ :=
  h.projected_symm hs x y

theorem projection_inner (h : IsUnitOperator T) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (x : E) :
    ⟪h.projection hs x, h.projection ht x⟫_ℝ = (h.scalarMeasure x).real (s ∩ t) :=
  h.projected_inner hs ht x

theorem projection_norm (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    ‖h.projection hs x‖ ^ 2 = (h.scalarMeasure x).real s :=
  h.projected_norm hs x

theorem projection_bound (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    ‖h.projection hs x‖ ≤ ‖x‖ := h.projected_bound hs x

@[simp] theorem projection_univ (h : IsUnitOperator T) (x : E) :
    h.projection MeasurableSet.univ x = x := h.projected_univ x

theorem projection_quad (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    ⟪h.projection hs x, x⟫_ℝ = (h.scalarMeasure x).real s := by
  have hh := h.projection_inner hs MeasurableSet.univ x
  rwa [h.projection_univ, Set.inter_univ] at hh

omit [CompleteSpace E] in
/-- A real symmetric operator is determined by its quadratic form. -/
theorem symmetric_ext {S R : E →L[ℝ] E}
    (hS : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ)
    (hR : ∀ a b, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ)
    (hq : ∀ a, ⟪S a, a⟫_ℝ = ⟪R a, a⟫_ℝ) : S = R := by
  ext x
  apply ext_inner_right ℝ
  intro y
  have ha := hq (x + y)
  simp only [map_add, inner_add_left, inner_add_right] at ha
  have hs : ⟪S y, x⟫_ℝ = ⟪S x, y⟫_ℝ := (hS y x).trans (real_inner_comm _ _)
  have hr : ⟪R y, x⟫_ℝ = ⟪R x, y⟫_ℝ := (hR y x).trans (real_inner_comm _ _)
  linarith [hq x, hq y]

theorem projection_idempotent (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    h.projection hs (h.projection hs x) = h.projection hs x := by
  have he : (h.projection hs).comp (h.projection hs) = h.projection hs := by
    refine symmetric_ext ?_ (h.projection_symm hs) ?_
    · intro a b
      change ⟪h.projection hs (h.projection hs a), b⟫_ℝ =
        ⟪a, h.projection hs (h.projection hs b)⟫_ℝ
      rw [h.projection_symm, h.projection_symm]
    · intro a
      change ⟪h.projection hs (h.projection hs a), a⟫_ℝ = _
      rw [h.projection_symm, h.projection_inner, Set.inter_self, h.projection_quad]
  exact DFunLike.congr_fun he x

theorem projection_subset (h : IsUnitOperator T) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) (x : E) :
    h.projection ht (h.projection hs x) = h.projection hs x := by
  let y := h.projection hs x
  have hy : h.projection hs y = y := h.projection_idempotent hs x
  have hi := h.projection_inner ht hs y
  rw [Set.inter_eq_self_of_subset_right hst, hy, ← h.projection_norm hs y, hy] at hi
  have he := h.projection_bound ht y
  change h.projection ht y = y
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_sq_le_sq _ le_rfl
  rw [norm_sub_sq_real, hi]
  linarith [pow_le_pow_left₀ (norm_nonneg _) he 2]

theorem projection_inter (h : IsUnitOperator T) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (x : E) :
    h.projection ht (h.projection hs x) = h.projection (hs.inter ht) x := by
  let u := h.projection hs x
  let v := h.projection (hs.inter ht) x
  have hu : h.projection hs u = u := h.projection_idempotent hs x
  have hv : h.projection ht v = v :=
    h.projection_subset (hs.inter ht) ht Set.inter_subset_right x
  have hi : ⟪u, v⟫_ℝ = ‖v‖ ^ 2 := by
    dsimp [u, v]
    rw [h.projection_inner, ← Set.inter_assoc, Set.inter_self, h.projection_norm]
  have he : ‖h.projection ht u‖ ^ 2 = ‖v‖ ^ 2 := by
    have hh := h.projection_inner hs ht u
    rw [hu, real_inner_comm, h.projection_quad, ← h.projection_norm ht u,
      ← h.projection_norm (hs.inter ht) u] at hh
    have eq : h.projection (hs.inter ht) u = v := by
      apply ext_inner_right ℝ
      intro y
      dsimp [u, v]
      rw [h.projection_symm, h.projection_symm, h.projection_symm,
        h.projection_subset (hs.inter ht) hs Set.inter_subset_left y]
    rwa [eq] at hh
  change h.projection ht u = v
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hz : ‖h.projection ht u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, he, h.projection_symm, hv, hi]
    ring
  exact sq_eq_zero_iff.mp hz

end Kirchhoff.Weights.IsUnitOperator
