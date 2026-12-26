module

public import Weights.BoundaryRegularModelOutcome
public import Weights.BoundaryRegularModelGevrey
public import Weights.BoundaryRegularModelGraphNorm
public import Weights.BoundaryRegularModelMoments

@[expose] public section

/-!
# The common pair for all Gevrey orders on a Euclidean open set

This is a consequence of the same frequency-moment outcome. No order
or radius enters the selection of the data or of the solution.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Damping
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {ho : IsOpen Ω}
  {γ φ : ℝ → ℝ} {δ σ ε : ℝ}

def EuclideanGevreyOutcome (ho : IsOpen Ω) (b : Boundary) (γ φ : ℝ → ℝ)
    (ε s₀ : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
    IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      γ φ ε T P Q D ∧
    AllGevreyRadii (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      s₀ (P 0) (Q 0) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
    (Bornology.IsBounded Ω → SmoothBoundary Ω →
      ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W)

theorem EuclideanOutcome.gevrey (h : EuclideanOutcome ho b γ (LogWeights.weight σ) ε)
    (hσ : σ ≤ 1/4) :
    EuclideanGevreyOutcome ho b γ (LogWeights.weight σ) ε (1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,D,Z,F,V,A,W,hi,h'⟩ := h
  exact ⟨T,P,Q,D,Z,F,V,A,W,hi,hi.gevrey hσ,h'⟩

theorem EuclideanOutcome.gevrey_undamped
    (h : EuclideanOutcome ho b (fun _ => 0) (LogWeights.weight 0) ε) :
    EuclideanGevreyOutcome ho b (fun _ => 0) (LogWeights.weight 0) ε 1 := by
  simpa using h.gevrey (by norm_num)

/-- The full pointwise and terminal conclusions with the improved
threshold one for zero damping. -/
theorem euclidean_power_example (ho : IsOpen Ω) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    (hlt : σ < 1/4)
    (h : Spectral.OperatorExample (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b))
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε) :
    EuclideanGevreyOutcome ho b (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ))
      ε (if δ = 0 then 1 else 1 / (1 - 2 * σ)) := by
  obtain ⟨T,P,Q,D,Z,F,V,A,W,hi,h'⟩ :=
    euclidean_operator_example ho (power_log_parameters hδ hσ hlt).1 h
  exact ⟨T,P,Q,D,Z,F,V,A,W,hi,hi.power_gevrey hlt,h'⟩

end Kirchhoff.Weights.Domains
