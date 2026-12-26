module

public import Weights.DomainRiemannianVolume

@[expose] public section

/-!
# Volume in one chart

We push forward the weighted coordinate volume by the inverse chart.
All uses of the inverse are confined to its open source, so the values
assigned to chart maps outside their domains have no effect.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Cometric

open MeasureTheory Filter Set

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
    [MeasurableSpace M] [BorelSpace M] (g : Cometric d M)

/-- Volume transported from the target of chart i, extended by zero
outside its source. -/
def localVolume (i : M) : Measure M :=
  ((volume.restrict (coords d i).target).withDensity
    (fun y => ENNReal.ofReal (g.ρ i y))).map (coords d i).symm

private theorem weighted_symm_aemeasurable (i : M) :
    AEMeasurable (coords d i).symm ((volume.restrict (coords d i).target).withDensity
      (fun y => ENNReal.ofReal (g.ρ i y))) :=
  ((coords d i).symm.continuousOn.aemeasurable (coords d i).open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem ae_weighted_target (i : M) :
    ∀ᵐ y ∂(volume.restrict (coords d i).target).withDensity (fun z => ENNReal.ofReal (g.ρ i z)),
      y ∈ (coords d i).target :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (coords d i).open_target.measurableSet)

theorem ae_localVolume_source (i : M) :
    ∀ᵐ p ∂g.localVolume i, p ∈ (coords d i).source := by
  apply (ae_map_iff (g.weighted_symm_aemeasurable i)
    (coords d i).open_source.measurableSet).2
  exact (g.ae_weighted_target i).mono fun _ hy => (coords d i).map_target hy

theorem localVolume_restrict_source (i : M) :
    (g.localVolume i).restrict (coords d i).source = g.localVolume i :=
  Measure.restrict_eq_self_of_ae_mem (g.ae_localVolume_source i)

/-- Coordinate formula valid for every measurable set on the manifold. -/
theorem localVolume_apply (i : M) (s : Set M) (hs : MeasurableSet s) :
    g.localVolume i s =
      ∫⁻ y in (coords d i).target ∩ (coords d i).symm ⁻¹' s, ENNReal.ofReal (g.ρ i y) := by
  rw [localVolume, Measure.map_apply_of_aemeasurable (g.weighted_symm_aemeasurable i) hs,
    withDensity_apply', Measure.restrict_restrict' (coords d i).open_target.measurableSet,
    inter_comm]

theorem map_localVolume (i : M) :
    (g.localVolume i).map (coords d i) =
      (volume.restrict (coords d i).target).withDensity (fun y => ENNReal.ofReal (g.ρ i y)) := by
  have h : AEMeasurable (coords d i) (g.localVolume i) := by
    rw [← g.localVolume_restrict_source i]
    exact chart_aemeasurable _ _
  have he : ((coords d i) ∘ (coords d i).symm) =ᵐ[
      (volume.restrict (coords d i).target).withDensity (fun y => ENNReal.ofReal (g.ρ i y))] id :=
    (g.ae_weighted_target i).mono fun _ hy => (coords d i).right_inv hy
  exact (AEMeasurable.map_map_of_aemeasurable h (g.weighted_symm_aemeasurable i)).trans
    ((Measure.map_congr he).trans Measure.map_id)

/-- The coordinate volume identity is equivalent to prescribing the
restriction of the measure to every preferred chart source. -/
theorem isVolume_iff_restrict (ν : Measure M) :
    g.IsVolume ν ↔ ∀ i, ν.restrict (coords d i).source = g.localVolume i := by
  constructor
  · intro h i
    have he := h i
    rw [Measure.restrict_eq_self_of_ae_mem (ae_target (coords d i) ν)] at he
    rw [← map_symm_chartMeasure (coords d i) ν, he]
    rfl
  · intro h i
    rw [Measure.restrict_eq_self_of_ae_mem (ae_target (coords d i) ν), chartMeasure, h i]
    exact g.map_localVolume i

end Kirchhoff.Weights.Domains.Chart.Cometric
