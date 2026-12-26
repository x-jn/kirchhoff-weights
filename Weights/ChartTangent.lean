module

public import Weights.ChartTangentDefs
public import Weights.ChartTangentFrame
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# The covariant metric in preferred coordinates

We take the Gram operator of the inverse tangent trivialization using
the supplied Riemannian inner product on the fibre. Smoothness follows
entrywise from smoothness of inner products of smooth tangent sections.
No distance, completeness of the manifold, or choice of a global frame
is used.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem chartTangent_surjective {i p : M} (hp : p ∈ (coords d i).source) :
    Function.Surjective (chartTangent (d := d) i p) := by
  let e := trivializationAt (Space d) (TangentSpace 𝓘(ℝ, Space d)) i
  have h : p ∈ e.baseSet := hp
  exact fun v => ⟨e.continuousLinearMapAt ℝ p v,e.symmL_continuousLinearMapAt h v⟩

variable [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]

/-- Gram operator in chart i at the point p of the manifold. -/
def tangentGramAt (i p : M) : Space d →L[ℝ] Space d :=
  (chartTangent (d := d) i p).adjoint.comp (chartTangent i p)

theorem tangentGramAt_inner (i p : M) (u v : Space d) :
    ⟪tangentGramAt i p u,v⟫ = ⟪chartTangent i p u,chartTangent i p v⟫ :=
  ContinuousLinearMap.adjoint_inner_left (chartTangent i p) v (chartTangent i p u)

/-- The same Gram operator as a function of coordinate values. -/
def tangentGram (i : M) (y : Space d) : Space d →L[ℝ] Space d :=
  tangentGramAt i ((coords d i).symm y)

theorem tangentGram_coords (i p : M) (hp : p ∈ (coords d i).source) :
    tangentGram i (coords d i p) = tangentGramAt (d := d) i p := by
  rw [tangentGram,(coords d i).left_inv hp]

theorem tangentGram_inner (i : M) (y u v : Space d) :
    ⟪tangentGram i y u,v⟫ =
      ⟪chartTangent i ((coords d i).symm y) u,chartTangent i ((coords d i).symm y) v⟫ :=
  tangentGramAt_inner i _ u v

theorem tangentGram_pos (i : M) (y : Space d) (hy : y ∈ (coords d i).target)
    (u : Space d) (hu : u ≠ 0) : 0 < ⟪tangentGram i y u,u⟫ := by
  rw [tangentGram_inner]
  apply real_inner_self_pos.mpr
  intro h
  apply hu
  apply chartTangent_injective ((coords d i).map_target hy)
  rw [h,map_zero]

theorem tangentGram_transition (i j p : M)
    (hi : p ∈ (coords d i).source) (hj : p ∈ (coords d j).source) (u v : Space d) :
    let D := fderiv ℝ («change» j i) (coords d j p)
    ⟪tangentGram i (coords d i p) (D u),D v⟫ = ⟪tangentGram j (coords d j p) u,v⟫ := by
  dsimp only
  rw [tangentGram_coords i p hi,tangentGram_coords j p hj,
    tangentGramAt_inner,tangentGramAt_inner,
    chartTangent_change i j p hi hj u,chartTangent_change i j p hi hj v]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d)
    (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]

theorem tangentGram_pair_smooth (i : M) (u v : Space d) :
    ContDiffOn ℝ ∞ (fun y => ⟪tangentGram i y u,v⟫) (coords d i).target := by
  have hs : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞
      (fun p => ⟪chartTangent i p u,chartTangent i p v⟫) (coords d i).source :=
    ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, Space d)) (IM := 𝓘(ℝ, Space d)) (F := Space d)
      (E := fun p : M => TangentSpace 𝓘(ℝ, Space d) p) (b := id) (v := fun p => chartTangent i p u)
      (w := fun p => chartTangent i p v) (chartTangent_smooth i u) (chartTangent_smooth i v)
  have hc := (hs.comp (contMDiffOn_chart_symm (x := i))
    (fun _ hy => (coords d i).map_target hy)).contDiffOn
  exact hc.congr (fun y _ => tangentGram_inner i y u v)

theorem tangentGram_smooth (i : M) :
    ContDiffOn ℝ ∞ (tangentGram (d := d) i) (coords d i).target := by
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_euclidean.mpr fun k => ?_
  refine (tangentGram_pair_smooth i u (dir k)).congr fun y _ => ?_
  simp [dir,EuclideanSpace.inner_single_right]

variable (d M) in
/-- Covariant coordinate tensor of the given smooth Riemannian tangent bundle. -/
def tangentMetric : MetricTensor d M where
  G := tangentGram
  smooth := tangentGram_smooth
  symm i y _ u v := by
    rw [← real_inner_comm u,tangentGram_inner,tangentGram_inner,real_inner_comm]
  pos := tangentGram_pos
  transition := tangentGram_transition

theorem tangentMetric_inner (i : M) (y u v : Space d) :
    ⟪(tangentMetric d M).G i y u,v⟫ =
      ⟪chartTangent i ((coords d i).symm y) u,chartTangent i ((coords d i).symm y) v⟫ :=
  tangentGram_inner i y u v

set_option backward.isDefEq.respectTransparency false in
/-- On the actual chart target the pairing is the Riemannian inner
product of the two vectors pushed forward by the inverse chart. -/
theorem tangentMetric_inner_mfderiv (i : M) {y : Space d} (hy : y ∈ (coords d i).target)
    (u v : Space d) :
    ⟪(tangentMetric d M).G i y u,v⟫ =
      ⟪mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) (coords d i).symm y u,
        mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) (coords d i).symm y v⟫ := by
  rw [tangentMetric_inner,chartTangent_mfderiv i hy]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In particular each matrix entry is the original bundle metric on
the coordinate tangent vectors. -/
theorem tangentMetric_entry (i : M) {y : Space d} (hy : y ∈ (coords d i).target)
    (k l : Fin d) :
    (tangentMetric d M).G i y (dir k) l =
      r.g.inner ((coords d i).symm y)
        (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) (coords d i).symm y (dir k))
        (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) (coords d i).symm y (dir l)) := by
  have he : (tangentMetric d M).G i y (dir k) l =
      ⟪(tangentMetric d M).G i y (dir k),dir l⟫ := by
    simp [dir,EuclideanSpace.inner_single_right]
  exact he.trans (tangentMetric_inner_mfderiv i hy (dir k) (dir l))

end Kirchhoff.Weights.Domains.Chart
