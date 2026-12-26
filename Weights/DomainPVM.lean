module

public import Weights.DomainProjection

/-!
# Strong countable additivity and uniqueness of the real resolution

The squared error after a finite partial sum is the scalar measure of
the omitted sets. Uniqueness already follows from polynomial tests via
Weierstrass approximation.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.IsUnitOperator

open Filter Topology MeasureTheory Polynomial
open scoped InnerProductSpace unitInterval ENNReal Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}
variable {s t : Set I}

theorem projection_eq_zero_iff (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    h.projection hs x = 0 ↔ h.scalarMeasure x s = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, h.projection_norm, measureReal_eq_zero_iff]

@[simp] theorem projection_empty (h : IsUnitOperator T) (x : E) :
    h.projection MeasurableSet.empty x = 0 :=
  (h.projection_eq_zero_iff _ x).mpr measure_empty

theorem projection_disjoint (h : IsUnitOperator T) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : Disjoint s t) (x y : E) :
    ⟪h.projection hs x, h.projection ht y⟫_ℝ = 0 := by
  rw [← h.projection_symm, h.projection_inter]
  have he : h.projection (hs.inter ht) x = 0 := by
    rw [h.projection_eq_zero_iff, Set.disjoint_iff_inter_eq_empty.mp hst, measure_empty]
  rw [he, inner_zero_left]

theorem scalarMeasure_projection (h : IsUnitOperator T) (hs : MeasurableSet s) (x : E) :
    h.scalarMeasure (h.projection hs x) = (h.scalarMeasure x).restrict s := by
  ext t ht
  rw [Measure.restrict_apply ht, Set.inter_comm]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (measure_ne_top (h.scalarMeasure x) (s ∩ t))]
  apply congrArg ENNReal.ofReal
  change (h.scalarMeasure _).real t = (h.scalarMeasure _).real (s ∩ t)
  rw [← h.projection_norm ht, h.projection_inter, h.projection_norm]

variable {ι : Type*} [Countable ι] {u : ι → Set I}

private theorem measureReal_hasSum (μ : Measure I) [IsFiniteMeasure μ]
    (hm : ∀ i, MeasurableSet (u i)) (hd : Pairwise (fun i j => Disjoint (u i) (u j))) :
    HasSum (fun i => μ.real (u i)) (μ.real (⋃ i, u i)) := by
  have hne : ∑' i, μ (u i) ≠ ∞ := by
    rw [← measure_iUnion hd hm]
    exact measure_ne_top _ _
  have hh := (ENNReal.summable_toReal hne).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (u i)), ← measure_iUnion hd hm] at hh
  exact hh

private theorem projection_partial_error (h : IsUnitOperator T) (x : E)
    (hm : ∀ i, MeasurableSet (u i)) (hd : Pairwise (fun i j => Disjoint (u i) (u j)))
    (F : Finset ι) :
    ‖(∑ i ∈ F, h.projection (hm i) x) - h.projection (MeasurableSet.iUnion hm) x‖ ^ 2 =
      (h.scalarMeasure x).real (⋃ i, u i) - ∑ i ∈ F, (h.scalarMeasure x).real (u i) := by
  have h1 : ‖∑ i ∈ F, h.projection (hm i) x‖ ^ 2 =
      ∑ i ∈ F, (h.scalarMeasure x).real (u i) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_self_eq_norm_sq, h.projection_norm]
    · intro j _ hji
      exact h.projection_disjoint (hm i) (hm j) (hd hji.symm) x x
  have h2 : ⟪∑ i ∈ F, h.projection (hm i) x,
      h.projection (MeasurableSet.iUnion hm) x⟫_ℝ = ∑ i ∈ F, (h.scalarMeasure x).real (u i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.projection_inner, Set.inter_eq_self_of_subset_left (Set.subset_iUnion u i)]
  rw [norm_sub_sq_real, h1, h2, h.projection_norm]
  ring

/-- Strong countable additivity, including arbitrary countable index types. -/
theorem projection_hasSum (h : IsUnitOperator T) (x : E)
    (hm : ∀ i, MeasurableSet (u i)) (hd : Pairwise (fun i j => Disjoint (u i) (u j))) :
    HasSum (fun i => h.projection (hm i) x) (h.projection (MeasurableSet.iUnion hm) x) := by
  have ht : Tendsto (fun F : Finset ι => ∑ i ∈ F, (h.scalarMeasure x).real (u i))
      atTop (𝓝 ((h.scalarMeasure x).real (⋃ i, u i))) :=
    measureReal_hasSum _ hm hd
  have hz := (tendsto_const_nhds (x := (h.scalarMeasure x).real (⋃ i, u i))).sub ht
  rw [sub_self] at hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := hz.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' (.of_forall fun F => ?_)
  rw [← h.projection_partial_error x hm hd F, Real.sqrt_sq (norm_nonneg _)]

private theorem integral_continuous (μ : Measure I) [IsFiniteMeasure μ] :
    Continuous (fun f : C(I, ℝ) => ∫ t, f t ∂μ) := by
  let j : C(I, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have he : (fun f : C(I, ℝ) => ∫ t, f t ∂μ) =
      fun f : C(I, ℝ) => ⟪j (ContinuousMap.const I 1), j f⟫_ℝ := by
    funext f
    dsimp [j]
    rw [ContinuousMap.inner_toLp]
    simp
  rw [he]
  exact continuous_const.inner j.continuous

/-- The bounded operator determines every scalar measure by polynomial tests. -/
theorem scalarMeasure_unique_poly (h : IsUnitOperator T) (x : E) (ν : Measure I)
    [IsFiniteMeasure ν] (he : ∀ p : ℝ[X], ∫ t : I, p.eval (t : ℝ) ∂ν = ⟪aeval T p x, x⟫_ℝ) :
    ν = h.scalarMeasure x := by
  have hd : DenseRange restrictPoly := by
    intro f
    rw [show Set.range restrictPoly = (polynomialFunctions I : Set C(I, ℝ)) from
      (polynomialFunctions_coe I).symm]
    exact continuousMap_mem_polynomialFunctions_closure 0 1 f
  apply h.scalarMeasure_unique
  intro f
  refine hd.induction_on (p := fun g => ∫ t, g t ∂ν = ⟪h.calculus g x, x⟫_ℝ) f
    (isClosed_eq (integral_continuous ν)
      ((h.calculus_continuous.clm_apply continuous_const).inner continuous_const)) ?_
  intro p
  rw [restrictPoly, h.calculus_poly]
  exact he p

/-- A second family of symmetric maps whose scalar measures have the
correct polynomial moments is the same resolution on all Borel sets. -/
theorem projection_unique (h : IsUnitOperator T) (hs : MeasurableSet s)
    (P : E →L[ℝ] E) (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (ν : E → Measure I) [∀ x, IsFiniteMeasure (ν x)]
    (hp : ∀ x, ⟪P x, x⟫_ℝ = (ν x).real s)
    (hm : ∀ x, ∀ p : ℝ[X], ∫ t : I, p.eval (t : ℝ) ∂ν x = ⟪aeval T p x, x⟫_ℝ) :
    P = h.projection hs := by
  refine symmetric_ext hP (h.projection_symm hs) fun x => ?_
  rw [hp, h.scalarMeasure_unique_poly x (ν x) (hm x), h.projection_quad]

end Kirchhoff.Weights.IsUnitOperator
