module

public import Weights.DomainManifoldDynamics
public import Weights.BoundaryRegularModelGevrey

@[expose] public section

/-!
# From the operator example to the Riemannian equation

The data, solution, time and initial projections are those of one
operator example. Spatial regularity and pointwise meaning are derived
on the manifold, including for the two forms on incomplete metrics.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

open Damping

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M}
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]
  {b : Boundary} {γ φ : ℝ → ℝ} {ε δ σ : ℝ}

def ManifoldOutcome (hν : g.IsVolume ν) (b : Boundary) (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q D Z : ℝ → Lp ℝ 2 ν) (F V B W : ℝ × M → ℝ),
    IntrinsicOutcome (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b)
      γ φ ε T P Q D ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    g.PointwiseKirchhoff ν (Ico 0 T) P Q Z D F V B W

theorem manifold_operator_example_borel (hν : g.IsVolume ν)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r))
    (h : Spectral.OperatorExample (laplacian_selfAdjoint hν b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative hν b)) γ φ ε) :
    ManifoldOutcome hν b γ φ ε := by
  obtain ⟨T,P,Q,D,hi,X,Z,rfl,hg,hs,hq,hz,he⟩ :=
    intrinsic_outcome (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b) hγ h
  obtain ⟨F,V,B,W,hw⟩ := pointwise_of_graph hν (uniqueDiffOn_Ico 0 T)
    (b := b) (X := X) (w := D) ⟨hg,hs⟩ hq hz he
  exact ⟨T,X 0,Q,D,Z,F,V,B,W,hi,hq,hz,hw⟩

theorem manifold_operator_example (hν : g.IsVolume ν) (hγ : RegularDamping γ)
    (h : Spectral.OperatorExample (laplacian_selfAdjoint hν b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative hν b)) γ φ ε) :
    ManifoldOutcome hν b γ φ ε := by
  have hm : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun a b hab => hγ.1 a.property b.property hab
  exact manifold_operator_example_borel hν hm.measurable h

def ManifoldGevreyOutcome (hν : g.IsVolume ν) (b : Boundary) (γ φ : ℝ → ℝ)
    (ε s₀ : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q D Z : ℝ → Lp ℝ 2 ν) (F V B W : ℝ × M → ℝ),
    IntrinsicOutcome (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b)
      γ φ ε T P Q D ∧
    AllGevreyRadii (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b)
      s₀ (P 0) (Q 0) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    g.PointwiseKirchhoff ν (Ico 0 T) P Q Z D F V B W

theorem ManifoldOutcome.gevrey {hν : g.IsVolume ν}
    (h : ManifoldOutcome hν b γ (LogWeights.weight σ) ε) (hσ : σ ≤ 1 / 4) :
    ManifoldGevreyOutcome hν b γ (LogWeights.weight σ) ε (1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,D,Z,F,V,B,W,hi,h'⟩ := h
  exact ⟨T,P,Q,D,Z,F,V,B,W,hi,hi.gevrey hσ,h'⟩

theorem ManifoldOutcome.gevrey_undamped {hν : g.IsVolume ν}
    (h : ManifoldOutcome hν b (fun _ => 0) (LogWeights.weight 0) ε) :
    ManifoldGevreyOutcome hν b (fun _ => 0) (LogWeights.weight 0) ε 1 := by
  simpa using h.gevrey (by norm_num)

theorem manifold_power_example (hν : g.IsVolume ν) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    (hlt : σ < 1/4)
    (h : Spectral.OperatorExample (laplacian_selfAdjoint hν b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative hν b))
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε) :
    ManifoldGevreyOutcome hν b (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ))
      ε (if δ = 0 then 1 else 1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,D,Z,F,V,B,W,hi,h'⟩ :=
    manifold_operator_example hν (power_log_parameters hδ hσ hlt).1 h
  exact ⟨T,P,Q,D,Z,F,V,B,W,hi,hi.power_gevrey hlt,h'⟩

end Cometric

end Kirchhoff.Weights.Domains.Chart
