module

public import Weights.DomainTests
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# A countable choice of coordinate frames

For a nonempty manifold we enumerate a countable subcover of the chart
sources and take the first chart containing the point. The choice itself
uses only the topology and the given charted space. In particular the
same selection is used for any Borel measure.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set TopologicalSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- Coordinate transition from chart i to chart j. -/
def «change» [ChartedSpace (Space d) M] (i j : M) (y : Space d) : Space d :=
  chartAt (Space d) j ((chartAt (Space d) i).symm y)

theorem exists_chart_selection (d : ℕ) (M : Type*) [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (Space d) M] :
    ∃ F : M → M, (∀ p, p ∈ (chartAt (Space d) (F p)).source) ∧
      (range F).Countable ∧ ∀ [MeasurableSpace M] [BorelSpace M], Measurable F := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨id,fun p => isEmptyElim p,countable_range id,fun {_ _} => measurable_id⟩
  | inr h =>
    obtain ⟨c,hc⟩ := isLindelof_univ.indexed_countable_subcover
      (fun i : M => (chartAt (Space d) i).source)
      (fun i => (chartAt (Space d) i).open_source)
      (iUnion_source_chartAt (Space d) M).ge
    have hp (p : M) : ∃ n, p ∈ (chartAt (Space d) (c n)).source :=
      mem_iUnion.mp (hc (mem_univ p))
    let k : M → ℕ := fun p => Nat.find (hp p)
    refine ⟨c ∘ k,fun p => Nat.find_spec (hp p),
      (countable_range c).mono (range_comp_subset_range k c),?_⟩
    intro m hm
    exact (measurable_of_countable c).comp (measurable_find hp
      (fun n => (chartAt (Space d) (c n)).open_source.measurableSet))

variable [SecondCountableTopology M]

/-- Index of the selected chart at p. -/
def selectChart (d : ℕ) [ChartedSpace (Space d) M] (p : M) : M :=
  (exists_chart_selection d M).choose p

theorem selectChart_mem (d : ℕ) [ChartedSpace (Space d) M] (p : M) :
    p ∈ (chartAt (Space d) (selectChart d p)).source :=
  (exists_chart_selection d M).choose_spec.1 p

theorem countable_range_selectChart (d : ℕ) [ChartedSpace (Space d) M] :
    (range (selectChart (M := M) d)).Countable :=
  (exists_chart_selection d M).choose_spec.2.1

theorem measurable_selectChart (d : ℕ) [ChartedSpace (Space d) M]
    [MeasurableSpace M] [BorelSpace M] : Measurable (selectChart (M := M) d) :=
  (exists_chart_selection d M).choose_spec.2.2

/-- Write a covector given in chart i in the selected chart j, then
apply the fibre map there. -/
def inFrame [ChartedSpace (Space d) M] (B : M → Space d → Space d →L[ℝ] Space d)
    (i p : M) : Space d →L[ℝ] Space d :=
  let j := selectChart d p
  let y := chartAt (Space d) j p
  (B j y).comp (fderiv ℝ («change» j i) y).adjoint

end Kirchhoff.Weights.Domains.Chart
