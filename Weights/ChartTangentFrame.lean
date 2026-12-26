module

public import Weights.DomainCometric
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

/-!
# The coordinate lift into the tangent bundle

The inverse of the tangent bundle trivialization sends an ordinary
coordinate vector to an actual tangent vector. This lift is injective
over the chart source and gives smooth vector fields there. On overlaps
the derivative of the ordinary coordinate change intertwines the lifts.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set Bundle
open scoped Manifold ContDiff

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

local notation "𝓔" => 𝓘(ℝ, Space d)

/-- Lift a coordinate vector in chart i to the tangent space at p. -/
def chartTangent (i p : M) : Space d →L[ℝ] TangentSpace 𝓔 p :=
  (trivializationAt (Space d) (TangentSpace 𝓔) i).symmL ℝ p

theorem chartTangent_injective {i p : M} (hp : p ∈ (coords d i).source) :
    Function.Injective (chartTangent (d := d) i p) := by
  let e := trivializationAt (Space d) (TangentSpace 𝓔) i
  have h : p ∈ e.baseSet := hp
  have hl : Function.LeftInverse (e.continuousLinearMapAt ℝ p) (chartTangent (d := d) i p) :=
    fun v => e.continuousLinearMapAt_symmL h v
  exact hl.injective

theorem chartTangent_smooth (i : M) (v : Space d) :
    ContMDiffOn 𝓔 (𝓘(ℝ, Space d).prod 𝓘(ℝ, Space d)) ∞
      (fun p => TotalSpace.mk' (Space d) p (chartTangent i p v)) (coords d i).source := by
  let e := trivializationAt (Space d) (TangentSpace 𝓔) i
  change ContMDiffOn 𝓔 (𝓘(ℝ, Space d).prod 𝓘(ℝ, Space d)) ∞
    (fun p => TotalSpace.mk' (Space d) p (e.symmL ℝ p v)) e.baseSet
  rw [e.contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := v)).congr fun p hp => ?_
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hp (e.symmL ℝ p v)).symm.trans
    (e.continuousLinearMapAt_symmL hp v)

/-- The boundaryless model turns the derivative within the range of
the model into the ordinary Euclidean derivative. -/
theorem tangentCoordChange_eq (i j p : M) :
    tangentCoordChange 𝓔 j i p = fderiv ℝ («change» j i) (coords d j p) := by
  rw [tangentCoordChange_def]
  change fderivWithin ℝ («change» j i) (range (@id (Space d))) (coords d j p) = _
  rw [range_id,fderivWithin_univ]

set_option backward.isDefEq.respectTransparency false in
theorem chartTangent_change (i j p : M)
    (hi : p ∈ (coords d i).source) (hj : p ∈ (coords d j).source) (u : Space d) :
    chartTangent i p (fderiv ℝ («change» j i) (coords d j p) u) = chartTangent j p u := by
  rw [← tangentCoordChange_eq,chartTangent,chartTangent,
    TangentBundle.symmL_trivializationAt_eq_core (I := 𝓔) hi,
    TangentBundle.symmL_trivializationAt_eq_core (I := 𝓔) hj]
  apply tangentCoordChange_comp (I := 𝓔) (w := j) (x := i) (y := p) (z := p)
  simp only [extChartAt_source]
  exact ⟨⟨hj,hi⟩,mem_chart_source _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in the target chart gives the differential of the
inverse coordinate map, including its base point in the tangent bundle. -/
theorem chartTangent_mfderiv (i : M) {y : Space d} (hy : y ∈ (coords d i).target) :
    chartTangent (d := d) i ((coords d i).symm y) = mfderiv 𝓔 𝓔 (coords d i).symm y := by
  rw [chartTangent,TangentBundle.symmL_trivializationAt (I := 𝓔) ((coords d i).map_target hy)]
  change mfderivWithin 𝓔 𝓔 (coords d i).symm (range (@id (Space d)))
    (coords d i ((coords d i).symm y)) = _
  rw [range_id,mfderivWithin_univ,(coords d i).right_inv hy]

end Kirchhoff.Weights.Domains.Chart
