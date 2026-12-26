module

public import Weights.DomainCometric
public import Weights.ChartVolume
public import Weights.ChartWeakBasic

/-!
# Riemannian volume and the local Laplace operator
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)

/-- Volume density of the metric inverse to the cometric. -/
def ρ (i : M) : Space d → ℝ := density (g.G i)

theorem smooth_density (i : M) : ContDiffOn ℝ ∞ (g.ρ i) (coords d i).target :=
  density_smooth (coords d i).open_target (g.smooth i) (g.symm i) (g.pos i)

theorem pos_density (i : M) : ∀ y ∈ (coords d i).target, 0 < g.ρ i y :=
  density_pos (coords d i).open_target (g.smooth i) (g.symm i) (g.pos i)

/-- First-order coefficients of the Laplace operator. -/
def drift (i : M) : Space d → Space d := driftField (g.G i) (g.ρ i)

theorem smooth_drift (i : M) : ContDiffOn ℝ ∞ (g.drift i) (coords d i).target :=
  driftField_smooth (coords d i).open_target (g.smooth i) (g.smooth_density i) (g.pos_density i)

/-- Positive Laplace expression in the given chart. -/
def negLap (i : M) (F : M → ℝ) (x : Space d) : ℝ :=
  expression (g.G i) (g.drift i) (inCoords d i F) x

variable [MeasurableSpace M] [BorelSpace M]

/-- The coordinate definition of the Riemannian volume measure. -/
def IsVolume (ν : Measure M) : Prop :=
  ∀ i, (chartMeasure (coords d i) ν).restrict (coords d i).target =
    (volume.restrict (coords d i).target).withDensity (fun y => ENNReal.ofReal (g.ρ i y))

theorem IsVolume.regular {g : Cometric d M} {ν : Measure M} (h : g.IsVolume ν) :
    ν.IsOpenPosMeasure ∧ IsFiniteMeasureOnCompacts ν :=
  volume_regular (ρ := g.ρ) (fun i => (g.smooth_density i).continuousOn) g.pos_density h

end Cometric

end Kirchhoff.Weights.Domains.Chart
