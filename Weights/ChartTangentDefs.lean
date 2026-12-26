module

public import Weights.DomainCometric

@[expose] public section

/-!
# Covariant metric tensors in a smooth atlas

The transition is the derivative from coordinates in j to coordinates
in i. Its two occurrences act on tangent vectors, before applying the
metric in chart i.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open scoped ContDiff RealInnerProductSpace

/-- A smooth positive definite covariant tensor in the preferred charts. -/
structure MetricTensor (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Space d) M] where
  G : M → Space d → Space d →L[ℝ] Space d
  smooth : ∀ i, ContDiffOn ℝ ∞ (G i) (coords d i).target
  symm : ∀ i, ∀ y ∈ (coords d i).target, ∀ u v, ⟪G i y u,v⟫ = ⟪u,G i y v⟫
  pos : ∀ i, ∀ y ∈ (coords d i).target, ∀ u, u ≠ 0 → 0 < ⟪G i y u,u⟫
  transition : ∀ i j p, p ∈ (coords d i).source → p ∈ (coords d j).source →
    ∀ u v : Space d,
    let D := fderiv ℝ («change» j i) (coords d j p)
    ⟪G i (coords d i p) (D u),D v⟫ = ⟪G j (coords d j p) u,v⟫

end Kirchhoff.Weights.Domains.Chart
