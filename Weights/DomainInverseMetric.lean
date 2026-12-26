module

public import Weights.DomainDualMetric
public import Weights.DomainMovingFrame
public import Weights.DomainRiemannianVolume
public import Weights.ChartTangentDefs

/-!
# The cometric, volume density and gradient of a covariant tensor
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


namespace MetricTensor

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (m : MetricTensor d M)


/-- The inverse metric, acting on coordinate covectors. -/
def cometric : Cometric d M where
  G i y := (m.G i y).inverse
  smooth i := DualMetric.smooth (m.smooth i) (m.pos i)
  symm i y hy := DualMetric.symmetric (DualMetric.invertible (m.pos i y hy)) (m.symm i y hy)
  pos i y hy := DualMetric.positive (m.pos i y hy)
  transition i j p hi hj :=
    DualMetric.transform (m.pos i _ ((coords d i).map_source hi))
      (m.pos j _ ((coords d j).map_source hj)) (m.transition i j p hi hj)

theorem metric_cometric (i : M) (y : Space d) (hy : y ∈ (coords d i).target) (u : Space d) :
    m.G i y (m.cometric.G i y u) = u :=
  DualMetric.apply_inverse (DualMetric.invertible (m.pos i y hy)) u

theorem cometric_metric (i : M) (y : Space d) (hy : y ∈ (coords d i).target) (u : Space d) :
    m.cometric.G i y (m.G i y u) = u :=
  (DualMetric.invertible (m.pos i y hy)).inverse_apply_eq.mpr rfl

theorem density_eq_sqrt_det (i : M) (y : Space d) (hy : y ∈ (coords d i).target) :
    m.cometric.ρ i y = Real.sqrt (LinearMap.det (m.G i y).toLinearMap) := by
  have he : (m.G i y).toLinearMap.comp (m.cometric.G i y).toLinearMap = LinearMap.id :=
    LinearMap.ext (m.metric_cometric i y hy)
  have hi := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at hi
  rw [Cometric.ρ,density,← Real.sqrt_inv, inv_eq_of_mul_eq_one_left hi]

/-- The coordinate components of the Riemannian gradient. -/
def grad (i : M) (F : M → ℝ) (y : Space d) :=
  m.cometric.G i y (_root_.gradient (inCoords d i F) y)

theorem grad_pair (i : M) (F : M → ℝ) (y : Space d) (hy : y ∈ (coords d i).target)
    (u : Space d) :
    ⟪m.G i y (m.grad i F y),u⟫ = fderiv ℝ (inCoords d i F) y u := by
  rw [grad, m.metric_cometric i y hy, inner_gradient_left]

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem grad_norm_sq {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) :
    ‖m.cometric.grad F p‖ ^ 2 = ⟪m.G i (coords d i p) (m.grad i F (coords d i p)),
      m.grad i F (coords d i p)⟫ := by
  rw [grad, m.metric_cometric i _ ((coords d i).map_source hp), real_inner_comm]
  exact m.cometric.norm_grad_sq hF i p hp

end MetricTensor

end Kirchhoff.Weights.Domains.Chart
