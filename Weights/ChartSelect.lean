module

public import Weights.ChartSelectDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

@[expose] public section

/-!
# Borel measurability of the frame conversion

Only the fixed-chart maps need be continuous. No regularity is imposed
on the dependence of the given maps B on their chart labels. On each
overlap we compose B with the adjoint of the derivative of the ordinary
coordinate transition, then use the countably many measurable fibres of
the selected chart. All maps are extended by zero off their valid sets.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set TopologicalSpace
open scoped Manifold ContDiff

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

section Transition

variable [ChartedSpace (Space d) M] [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem smooth_change (i j : M) : ContDiffOn ℝ ∞ («change» i j)
    ((chartAt (Space d) i).target ∩
      (chartAt (Space d) i).symm ⁻¹' (chartAt (Space d) j).source) := by
  have h := (contDiffGroupoid ∞ 𝓘(ℝ, Space d)).compatible
    (chart_mem_atlas (Space d) i) (chart_mem_atlas (Space d) j)
  have h' : ContDiffOn ℝ ∞ («change» i j)
      (((chartAt (Space d) i).target ∩
        (chartAt (Space d) i).symm ⁻¹' (chartAt (Space d) j).source) ∩
        range (@id (Space d))) := h.1
  exact h'.mono (fun x hx => ⟨hx,x,rfl⟩)

theorem continuousOn_change_deriv (i j : M) :
    ContinuousOn (fun p => fderiv ℝ («change» i j) (chartAt (Space d) i p))
      ((chartAt (Space d) j).source ∩ (chartAt (Space d) i).source) := by
  have ho := (chartAt (Space d) i).symm.isOpen_inter_preimage (chartAt (Space d) j).open_source
  have h := ((smooth_change (d := d) i j).fderiv_of_isOpen (m := ∞) ho (by simp)).continuousOn
  refine h.comp ((chartAt (Space d) i).continuousOn.mono inter_subset_right) ?_
  intro p hp
  exact ⟨(chartAt (Space d) i).map_source hp.2,
    mem_preimage.mpr (by rw [(chartAt (Space d) i).left_inv hp.2]; exact hp.1)⟩

end Transition

variable [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- A family of measurable maps can be evaluated in the selected chart
even if the family is not jointly measurable in its two arguments. -/
theorem measurable_selectChart_apply (d : ℕ) [ChartedSpace (Space d) M]
    {E : Type*} [MeasurableSpace E] {F : M → M → E} (hF : ∀ j, Measurable (F j)) :
    Measurable (fun p => F (selectChart d p) p) := by
  intro t ht
  have h : (fun p => F (selectChart d p) p) ⁻¹' t =
      ⋃ j ∈ range (selectChart (M := M) d),
        (selectChart d) ⁻¹' {j} ∩ (F j) ⁻¹' t := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun hp => ⟨_,⟨p,rfl⟩,rfl,hp⟩,by rintro ⟨j,_,rfl,hp⟩; exact hp⟩
  rw [h]
  exact MeasurableSet.biUnion (countable_range_selectChart d) fun j _ =>
    ((measurable_selectChart d) (measurableSet_singleton j)).inter (hF j ht)

variable [ChartedSpace (Space d) M] [IsManifold 𝓘(ℝ, Space d) ∞ M]

/-- The frame conversion is Borel measurable on the chart source, as
expressed by measurability of its zero extension. -/
theorem measurableOn_inFrame {B : M → Space d → Space d →L[ℝ] Space d}
    (hB : ∀ i, ContinuousOn (B i) (chartAt (Space d) i).target) (i : M) :
    Measurable ((chartAt (Space d) i).source.indicator (inFrame B i)) := by
  classical
  let s (j : M) := (chartAt (Space d) i).source ∩ (chartAt (Space d) j).source
  let F (j p : M) :=
    let y := chartAt (Space d) j p
    (B j y).comp (fderiv ℝ («change» j i) y).adjoint
  have hF (j : M) : ContinuousOn (F j) (s j) := by
    have hb : ContinuousOn (fun p => B j (chartAt (Space d) j p)) (s j) :=
      (hB j).comp ((chartAt (Space d) j).continuousOn.mono inter_subset_right)
        (fun _ hp => (chartAt (Space d) j).map_source hp.2)
    exact hb.clm_comp (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_change_deriv (d := d) j i))
  have hm (j : M) : Measurable ((s j).indicator (F j)) := by
    rw [← piecewise_eq_indicator]
    exact (hF j).measurable_piecewise continuousOn_const
      (((chartAt (Space d) i).open_source.inter (chartAt (Space d) j).open_source).measurableSet)
  have he : (chartAt (Space d) i).source.indicator (inFrame B i) =
      fun p => (s (selectChart d p)).indicator (F (selectChart d p)) p := by
    funext p
    by_cases hp : p ∈ (chartAt (Space d) i).source
    · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ s (selectChart d p) from
        ⟨hp,selectChart_mem d p⟩)]
      rfl
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ s (selectChart d p) from
        fun h => hp h.1)]
  rw [he]
  exact measurable_selectChart_apply d hm

/-- With any Borel measure, sections in the fixed chart can be converted
to the selected frames without losing almost everywhere measurability. -/
theorem aestronglyMeasurable_inFrame_apply {B : M → Space d → Space d →L[ℝ] Space d}
    (hB : ∀ i, ContinuousOn (B i) (chartAt (Space d) i).target) (i : M)
    {ν : MeasureTheory.Measure M} {v : M → Space d}
    (hv : MeasureTheory.AEStronglyMeasurable v (ν.restrict (chartAt (Space d) i).source)) :
    MeasureTheory.AEStronglyMeasurable (fun p => inFrame B i p (v p))
      (ν.restrict (chartAt (Space d) i).source) := by
  have hm : MeasureTheory.AEStronglyMeasurable (inFrame B i)
      (ν.restrict (chartAt (Space d) i).source) :=
    (aestronglyMeasurable_indicator_iff (chartAt (Space d) i).open_source.measurableSet).mp
      (measurableOn_inFrame hB i).aestronglyMeasurable
  have he : Continuous (fun z : (Space d →L[ℝ] Space d) × Space d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.comp_aestronglyMeasurable (hm.prodMk hv)

end Kirchhoff.Weights.Domains.Chart
