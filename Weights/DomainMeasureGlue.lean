module

public import Weights.ChartSelectDefs
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Gluing locally compatible measures on a smooth atlas

Use the measurable disjoint partition induced by the selected chart.
There is no local finiteness assumption in the gluing argument.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped RealInnerProductSpace

namespace AtlasMeasure

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Space d) M]

abbrev Index (d : ℕ) (M : Type*) [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (Space d) M] := ↥(range (selectChart (M := M) d))

local instance countableIndex : Countable (Index d M) :=
  (countable_range_selectChart (M := M) d).to_subtype

def piece (i : Index d M) : Set M := (selectChart d) ⁻¹' {(i : M)}

theorem piece_measurable (i : Index d M) : MeasurableSet (piece i) :=
  (measurable_selectChart d) (measurableSet_singleton _)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem piece_subset (i : Index d M) : piece i ⊆ (chartAt (Space d) (i : M)).source := by
  intro p hp
  change selectChart d p = i.val at hp
  rw [← hp]
  exact selectChart_mem _ _

theorem sum_pieces (d : ℕ) [ChartedSpace (Space d) M] (ν : Measure M)
    (S : Set M) (hs : MeasurableSet S) :
    (∑' i : Index d M, ν (S ∩ piece i)) = ν S := by
  have hu : ⋃ i : Index d M, S ∩ piece i = S := by
    ext p
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨⟨selectChart d p,p,rfl⟩,h,rfl⟩⟩
  have hd : Pairwise (fun i j : Index d M => Disjoint (S ∩ piece i) (S ∩ piece j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p h₁ h₂
    have hi : selectChart d p = i.val := h₁.2
    have hj : selectChart d p = j.val := h₂.2
    exact hij (Subtype.ext (hi.symm.trans hj))
  exact (measure_iUnion hd (fun i => hs.inter (piece_measurable i))).symm.trans (congrArg ν hu)

def join (d : ℕ) [ChartedSpace (Space d) M] (v : M → Measure M) : Measure M :=
  Measure.sum (fun i : Index d M => (v i).restrict (piece i))

variable (d) (v : M → Measure M)

omit [T2Space M] [BorelSpace M] in
theorem join_apply (S : Set M) (hs : MeasurableSet S) :
    join d v S = ∑' i : Index d M, v i (S ∩ piece i) := by
  rw [join,Measure.sum_apply _ hs]
  exact tsum_congr fun i => Measure.restrict_apply hs

theorem join_agrees
    (h : ∀ i j, ∀ S : Set M, MeasurableSet S → S ⊆ (chartAt (Space d) i).source →
      S ⊆ (chartAt (Space d) j).source → v i S = v j S)
    (i : M) (S : Set M) (hs : MeasurableSet S) (hi : S ⊆ (chartAt (Space d) i).source) :
    join d v S = v i S := by
  rw [join_apply d v S hs,← sum_pieces d (v i) S hs]
  exact tsum_congr fun j => h _ _ _ (hs.inter (piece_measurable j))
    (inter_subset_right.trans (piece_subset j)) (inter_subset_left.trans hi)

theorem join_unique (ν : Measure M)
    (h : ∀ i, ν.restrict (chartAt (Space d) i).source = v i) :
    ν = join d v := by
  ext S hs
  rw [join_apply d v S hs,← sum_pieces d ν S hs]
  apply tsum_congr
  intro i
  have hi : S ∩ piece i ⊆ (chartAt (Space d) (i : M)).source :=
    inter_subset_right.trans (piece_subset i)
  rw [← h,Measure.restrict_apply (hs.inter (piece_measurable i)),inter_eq_self_of_subset_left hi]

end AtlasMeasure

end Kirchhoff.Weights.Domains.Chart
