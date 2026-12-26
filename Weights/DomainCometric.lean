module

public import Weights.ChartSelectDefs
public import Weights.DomainChartTests
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A Riemannian cometric in the coordinate atlas
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

abbrev coords (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
    (i : M) := chartAt (Space d) i

/-- A smooth symmetric positive definite inverse metric matrix in every
preferred chart, satisfying the tensor transformation law. -/
structure Cometric (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Space d) M] where
  G : M → Space d → Space d →L[ℝ] Space d
  smooth : ∀ i, ContDiffOn ℝ ∞ (G i) (coords d i).target
  symm : ∀ i, ∀ y ∈ (coords d i).target, ∀ u v, ⟪G i y u,v⟫ = ⟪u,G i y v⟫
  pos : ∀ i, ∀ y ∈ (coords d i).target, ∀ u, u ≠ 0 → 0 < ⟪G i y u,u⟫
  transition : ∀ i j p, p ∈ (coords d i).source → p ∈ (coords d j).source →
    ∀ u v : Space d,
    let D := (fderiv ℝ («change» j i) (coords d j p)).adjoint
    ⟪G j (coords d j p) (D u),D v⟫ = ⟪G i (coords d i p) u,v⟫

def inCoords (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
    (i : M) (F : M → ℝ) : Space d → ℝ :=
  F ∘ (coords d i).symm

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem smooth_inCoords {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i : M) : ContDiffOn ℝ ∞ (inCoords d i F) (coords d i).target :=
  (hF.contMDiffOn.comp (contMDiffOn_chart_symm (x := i)) (t := univ)
    (fun _ _ => mem_univ _)).contDiffOn

theorem smooth_iff_inCoords {F : M → ℝ} :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F ↔
      ∀ i, ContDiffOn ℝ ∞ (inCoords d i F) (coords d i).target := by
  refine ⟨smooth_inCoords, fun h => ?_⟩
  apply contMDiff_of_locally_contMDiffOn
  intro p
  refine ⟨(coords d p).source, (coords d p).open_source, mem_chart_source _ _, ?_⟩
  have he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ (coords d p) (coords d p).source :=
    contMDiffOn_chart
  refine ((h p).contMDiffOn.comp he (fun _ hx => (coords d p).map_source hx)).congr ?_
  intro x hx
  simp only [inCoords, comp_apply, (coords d p).left_inv hx]

end Kirchhoff.Weights.Domains.Chart
