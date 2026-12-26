module

public import Weights.DomainPolynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Continuous functional calculus on a real Hilbert space

For a symmetric operator with quadratic form between zero and one, take
the closure of the graph of polynomial evaluation. The polynomial norm
bound proves that the closure is single-valued, Weierstrass approximation
and completeness give full domain, and square roots give positivity.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.IsUnitOperator

open Polynomial Filter Topology
open scoped InnerProductSpace Polynomial unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

abbrev restrictPoly : ℝ[X] →ₐ[ℝ] C(I, ℝ) := toContinuousMapOnAlgHom I

def polyPairs (T : E →L[ℝ] E) :
    ℝ[X] →ₐ[ℝ] C(I, ℝ) × (E →L[ℝ] E) :=
  restrictPoly.prod (aeval T)

def cGraph (T : E →L[ℝ] E) : Subalgebra ℝ (C(I, ℝ) × (E →L[ℝ] E)) :=
  (polyPairs T).range.topologicalClosure

theorem poly_eval_le (h : IsUnitOperator T) (p : ℝ[X]) :
    ‖aeval T p‖ ≤ ‖restrictPoly p‖ := by
  apply h.poly_bound p (norm_nonneg _)
  intro t ht
  exact (Real.norm_eq_abs _).symm.trans_le ((restrictPoly p).norm_coe_le_norm ⟨t, ht⟩)

theorem graph_le (h : IsUnitOperator T) {z : C(I, ℝ) × (E →L[ℝ] E)}
    (hz : z ∈ cGraph T) : ‖z.2‖ ≤ ‖z.1‖ := by
  apply (closure_minimal (s := ((polyPairs T).range : Set (C(I, ℝ) × (E →L[ℝ] E))))
    (t := {w | ‖w.2‖ ≤ ‖w.1‖}) _ (isClosed_le continuous_snd.norm continuous_fst.norm)) hz
  rintro _ ⟨p, rfl⟩
  exact h.poly_eval_le p

theorem graph_symm (h : IsUnitOperator T) {z : C(I, ℝ) × (E →L[ℝ] E)}
    (hz : z ∈ cGraph T) (x y : E) : ⟪z.2 x, y⟫_ℝ = ⟪x, z.2 y⟫_ℝ := by
  apply (closure_minimal (s := ((polyPairs T).range : Set (C(I, ℝ) × (E →L[ℝ] E))))
    (t := {w | ⟪w.2 x, y⟫_ℝ = ⟪x, w.2 y⟫_ℝ}) _
    (isClosed_eq ((continuous_snd.clm_apply continuous_const).inner continuous_const)
      (continuous_const.inner (continuous_snd.clm_apply continuous_const)))) hz
  rintro _ ⟨p, rfl⟩
  exact h.poly_symm p x y

theorem graph_unique (h : IsUnitOperator T) {f : C(I, ℝ)} {S R : E →L[ℝ] E}
    (hS : (f, S) ∈ cGraph T) (hR : (f, R) ∈ cGraph T) : S = R := by
  have hh : ‖S - R‖ ≤ ‖f - f‖ := h.graph_le ((cGraph T).sub_mem hS hR)
  rw [sub_self, norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

variable [CompleteSpace E]

theorem graph_exists (h : IsUnitOperator T) (f : C(I, ℝ)) :
    ∃ S : E →L[ℝ] E, (f, S) ∈ cGraph T := by
  have hf : f ∈ closure (Set.range restrictPoly) := by
    rw [show Set.range restrictPoly = (polynomialFunctions I : Set C(I, ℝ)) from
      (polynomialFunctions_coe I).symm]
    exact continuousMap_mem_polynomialFunctions_closure 0 1 f
  obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp hf
  change ∀ n, ∃ p, restrictPoly p = q n at hq
  choose p hp using hq
  have ht' : Tendsto (fun n => restrictPoly (p n)) atTop (𝓝 f) := by
    simp only [hp]
    exact ht
  have hc : CauchySeq (fun n => aeval T (p n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht'.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    simp only [dist_eq_norm, ← map_sub]
    exact h.poly_eval_le _
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨S, ?_⟩
  apply mem_closure_of_tendsto (ht'.prodMk_nhds hS)
  exact .of_forall fun n => ⟨p n, rfl⟩

def atFunction (h : IsUnitOperator T) (f : C(I, ℝ)) : E →L[ℝ] E :=
  Classical.choose (h.graph_exists f)

theorem atFunction_mem (h : IsUnitOperator T) (f : C(I, ℝ)) :
    (f, h.atFunction f) ∈ cGraph T :=
  Classical.choose_spec (h.graph_exists f)

/-- The real unital functional calculus of the given operator. -/
def calculus (h : IsUnitOperator T) : C(I, ℝ) →ₐ[ℝ] (E →L[ℝ] E) where
  toFun := h.atFunction
  map_zero' := h.graph_unique (h.atFunction_mem _) (cGraph T).zero_mem
  map_one' := h.graph_unique (h.atFunction_mem _) (cGraph T).one_mem
  map_add' f g := h.graph_unique (h.atFunction_mem _)
    ((cGraph T).add_mem (h.atFunction_mem f) (h.atFunction_mem g))
  map_mul' f g := h.graph_unique (h.atFunction_mem _)
    ((cGraph T).mul_mem (h.atFunction_mem f) (h.atFunction_mem g))
  commutes' r := h.graph_unique (h.atFunction_mem _) ((cGraph T).algebraMap_mem r)

/-- The coordinate multiplier on the unit interval. -/
def coordinate : C(I, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

@[simp] theorem coordinate_apply (t : I) : coordinate t = t.val := rfl

theorem calculus_poly (h : IsUnitOperator T) (p : ℝ[X]) :
    h.calculus (toContinuousMapOnAlgHom I p) = aeval T p := by
  apply h.graph_unique (h.atFunction_mem _)
  exact subset_closure (show (restrictPoly p, aeval T p) ∈ (polyPairs T).range from ⟨p, rfl⟩)

@[simp] theorem calculus_coordinate (h : IsUnitOperator T) : h.calculus coordinate = T := by
  have he : coordinate = toContinuousMapOnAlgHom I X := by
    ext t
    change (t : ℝ) = X.eval (t : ℝ)
    rw [eval_X]
  rw [he, h.calculus_poly, aeval_X]

@[simp] theorem calculus_const (h : IsUnitOperator T) (a : ℝ) (x : E) :
    h.calculus (ContinuousMap.const I a) x = a • x := by
  have he : ContinuousMap.const I a = algebraMap ℝ C(I, ℝ) a := by
    ext t
    rw [_root_.algebraMap_apply]
    rfl
  rw [he, AlgHom.commutes, ContinuousLinearMap.algebraMap_apply]

theorem calculus_le (h : IsUnitOperator T) (f : C(I, ℝ)) : ‖h.calculus f‖ ≤ ‖f‖ :=
  h.graph_le (h.atFunction_mem f)

theorem calculus_continuous (h : IsUnitOperator T) : Continuous h.calculus := by
  have hl : LipschitzWith 1 h.calculus := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact h.calculus_le _
  exact hl.continuous

theorem calculus_symm (h : IsUnitOperator T) (f : C(I, ℝ)) (x y : E) :
    ⟪h.calculus f x, y⟫_ℝ = ⟪x, h.calculus f y⟫_ℝ :=
  h.graph_symm (h.atFunction_mem f) x y

theorem calculus_prod (h : IsUnitOperator T) (f g : C(I, ℝ)) (x : E) :
    h.calculus (f * g) x = h.calculus f (h.calculus g x) := by
  rw [map_mul]
  rfl

theorem calculus_inner (h : IsUnitOperator T) (f g : C(I, ℝ)) (x y : E) :
    ⟪h.calculus f x, h.calculus g y⟫_ℝ = ⟪h.calculus (f * g) x, y⟫_ℝ := by
  rw [← h.calculus_symm, mul_comm, h.calculus_prod]

theorem calculus_norm_sq (h : IsUnitOperator T) (f : C(I, ℝ)) (x : E) :
    ‖h.calculus f x‖ ^ 2 = ⟪h.calculus (f ^ 2) x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sq f, h.calculus_inner]

theorem calculus_nonneg (h : IsUnitOperator T) {f : C(I, ℝ)} (hf : ∀ t, 0 ≤ f t) (x : E) :
    0 ≤ ⟪h.calculus f x, x⟫_ℝ := by
  let g : C(I, ℝ) := ⟨fun t => Real.sqrt (f t), f.continuous.sqrt⟩
  have he : g ^ 2 = f := by
    ext t
    change Real.sqrt (f t) ^ 2 = f t
    exact Real.sq_sqrt (hf t)
  rw [← he, ← h.calculus_norm_sq]
  exact sq_nonneg _

theorem calculus_mono (h : IsUnitOperator T) {f g : C(I, ℝ)} (hfg : ∀ t, f t ≤ g t) (x : E) :
    ⟪h.calculus f x, x⟫_ℝ ≤ ⟪h.calculus g x, x⟫_ℝ := by
  have hn := h.calculus_nonneg (f := g - f) (fun t => sub_nonneg.mpr (hfg t)) x
  rw [map_sub] at hn
  change 0 ≤ ⟪h.calculus g x - h.calculus f x, x⟫_ℝ at hn
  rw [inner_sub_left] at hn
  exact sub_nonneg.mp hn

end Kirchhoff.Weights.IsUnitOperator
