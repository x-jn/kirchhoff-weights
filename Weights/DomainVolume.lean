module

public import Weights.DomainMeasureGlue
public import Weights.ChartVolumeGlue

/-!
# Existence and uniqueness of the Riemannian measure
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]

def riemannianVolume : Measure M := AtlasMeasure.join d g.localVolume

theorem isVolume_riemannianVolume : g.IsVolume g.riemannianVolume := by
  refine (g.isVolume_iff_restrict _).mpr (fun i => ?_)
  ext S hs
  rw [Measure.restrict_apply hs]
  refine (AtlasMeasure.join_agrees d g.localVolume g.localVolume_agree i _
    (hs.inter (coords d i).open_source.measurableSet) inter_subset_right).trans ?_
  exact (Measure.restrict_apply (μ := g.localVolume i) hs).symm.trans
    (congrArg (fun μ : Measure M => μ S) (g.localVolume_restrict_source i))

omit [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem IsVolume.eq_riemannianVolume {g : Cometric d M} {ν : Measure M} (h : g.IsVolume ν) :
    ν = g.riemannianVolume :=
  AtlasMeasure.join_unique d g.localVolume ν ((g.isVolume_iff_restrict ν).mp h)

theorem existsUnique_volume : ∃! ν : Measure M, g.IsVolume ν :=
  ⟨_,g.isVolume_riemannianVolume,fun _ h => h.eq_riemannianVolume⟩

instance volume_finite_compacts : IsFiniteMeasureOnCompacts g.riemannianVolume :=
  g.isVolume_riemannianVolume.regular.2

instance volume_open_pos : g.riemannianVolume.IsOpenPosMeasure :=
  g.isVolume_riemannianVolume.regular.1

end Cometric

end Kirchhoff.Weights.Domains.Chart
