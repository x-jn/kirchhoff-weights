module

public import Weights.ChartTangent
public import Weights.DomainInverseMetric
public import Weights.DomainTangent

/-!
# Riemannian gradient and the quadratic integrand of the energy
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


open Bundle

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

variable [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d) (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]

/-- Candidate gradient computed using chart i at a point p. -/
def gradientIn (i : M) (F : M → ℝ) (p : M) : TangentSpace 𝓘(ℝ, Space d) p :=
  chartTangent i p ((tangentMetric d M).grad i F (coords d i p))

/-- The gradient in the actual Riemannian tangent space. -/
def riemannianGradient (F : M → ℝ) (p : M) : TangentSpace 𝓘(ℝ, Space d) p :=
  gradientIn p F p

set_option backward.isDefEq.respectTransparency false in
theorem gradientIn_pair {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) (v : TangentSpace 𝓘(ℝ, Space d) p) :
    ⟪gradientIn i F p,v⟫ = (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) F p v : ℝ) := by
  obtain ⟨u,rfl⟩ := chartTangent_surjective hp v
  rw [gradientIn, ← tangentGramAt_inner, ← tangentGram_coords i p hp]
  exact ((tangentMetric d M).grad_pair i F _ ((coords d i).map_source hp) u).trans
    (scalar_derivative hF i p hp u)

theorem riemannianGradient_pair {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (p : M) (v : TangentSpace 𝓘(ℝ, Space d) p) :
    ⟪riemannianGradient F p,v⟫ = (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) F p v : ℝ) :=
  gradientIn_pair hF p p (mem_chart_source _ _) v

theorem gradientIn_eq {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) :
    gradientIn (d := d) i F p = riemannianGradient F p := by
  apply ext_inner_right ℝ
  intro v
  exact (gradientIn_pair hF i p hp v).trans (riemannianGradient_pair hF p v).symm

variable [SecondCountableTopology M]

theorem gradient_norm_sq {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (p : M) :
    ‖(tangentMetric d M).cometric.grad F p‖ ^ 2 = ‖riemannianGradient (d := d) F p‖ ^ 2 := by
  have hp : p ∈ (coords d p).source := mem_chart_source _ _
  rw [(tangentMetric d M).grad_norm_sq hF p p hp,
    ← real_inner_self_eq_norm_sq, riemannianGradient, gradientIn, ← tangentGramAt_inner,
    ← tangentGram_coords p p hp]
  rfl

end Kirchhoff.Weights.Domains.Chart
