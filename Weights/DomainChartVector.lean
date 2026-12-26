module

public import Weights.DomainChartTests

/-!
# L² test vector fields in coordinates
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

abbrev Fields (d : ℕ) {M : Type*} [MeasurableSpace M] (ν : Measure M) :=
  Lp (Space d) 2 ν

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  (e : OpenPartialHomeomorph M (Space d)) (ν : Measure M)

theorem memLp_vector_coords (v : Fields d ν) :
    MemLp (v ∘ e.symm) 2 (chartMeasure e ν) := by
  have hm : MemLp (v : M → Space d) 2 ((chartMeasure e ν).map e.symm) := by
    rw [map_symm_chartMeasure]
    exact (Lp.memLp v).restrict _
  exact hm.comp_of_map (chart_symm_aemeasurable e ν)

def vectorExtend (f : Space d → Space d) : M → Space d :=
  e.source.indicator (f ∘ e)

theorem memLp_vectorExtend {f : Space d → Space d} (h : MemLp f 2 (chartMeasure e ν)) :
    MemLp (vectorExtend e f) 2 ν := by
  apply (memLp_indicator_iff_restrict e.open_source.measurableSet.nullMeasurableSet).mpr
  exact h.comp_of_map (chart_aemeasurable e ν)

def vectorVal {f : Space d → Space d} (h : MemLp f 2 (chartMeasure e ν)) : Fields d ν :=
  (memLp_vectorExtend e ν h).toLp _

theorem vectorVal_ae {f : Space d → Space d} (h : MemLp f 2 (chartMeasure e ν)) :
    (vectorVal e ν h : M → Space d) =ᵐ[ν] vectorExtend e f :=
  (memLp_vectorExtend e ν h).coeFn_toLp

theorem inner_vectorVal (v : Fields d ν) {f : Space d → Space d}
    (h : MemLp f 2 (chartMeasure e ν)) :
    ⟪v,vectorVal e ν h⟫ = ∫ y, ⟪f y,v (e.symm y)⟫ ∂chartMeasure e ν := by
  have hm : AEStronglyMeasurable (fun y => ⟪f y,v (e.symm y)⟫) (chartMeasure e ν) :=
    h.aestronglyMeasurable.inner (memLp_vector_coords e ν v).aestronglyMeasurable
  rw [L2.inner_def, chartMeasure, integral_map (chart_aemeasurable e ν) hm,
    ← integral_indicator e.open_source.measurableSet]
  apply integral_congr_ae
  filter_upwards [vectorVal_ae e ν h] with x hx
  by_cases hs : x ∈ e.source
  · rw [hx,vectorExtend, indicator_of_mem hs, indicator_of_mem hs, e.left_inv hs,
      comp_apply, real_inner_comm]
  · rw [hx,vectorExtend,indicator_of_notMem hs, indicator_of_notMem hs,inner_zero_right]

end Kirchhoff.Weights.Domains.Chart
