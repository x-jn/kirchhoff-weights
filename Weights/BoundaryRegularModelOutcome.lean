module

public import Weights.BoundaryRegularModelPDE
public import Weights.BoundaryRegularModelIntrinsic
public import Weights.BoundaryRegularModelTrace
public import Weights.BoundaryRegularSpectral
public import Weights.BoundaryRegularHalf

@[expose] public section

/-!
# The Euclidean conclusion for the operator example

On each open set, the graph curves, their spectral initial data, the full
left divergence and the smooth PDE representatives are obtained together.
A bounded smooth domain gives the stronger conclusion for the same fields.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Damping
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {γ φ : ℝ → ℝ} {ε : ℝ}

/-- Full physical conclusion on the specified open set. All spectral
conditions refer to the actual nonnegative Laplacian with the prescribed
form domain. -/
def EuclideanOutcome (ho : IsOpen Ω) (b : Boundary) (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ (T : ℝ) (P Q D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
    IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      γ φ ε T P Q D ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt P (Q t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
    PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
    (Bornology.IsBounded Ω → SmoothBoundary Ω →
      ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W)

/-- Transfer without any monotonicity or growth assumption on the
symbol beyond its measurability on the half-line. -/
theorem euclidean_operator_example_borel (ho : IsOpen Ω)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r))
    (h : Spectral.OperatorExample (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε) :
    EuclideanOutcome ho b γ φ ε := by
  obtain ⟨T,P,Q,D,hi,X,Z,h0,hg,hs,hv,ha,he⟩ :=
    intrinsic_outcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b) hγ h
  obtain ⟨F,V,A,W,hp,hb⟩ := kirchhoff_open_or_closure ho (convex_Ico 0 T)
    (uniqueDiffOn_Ico 0 T) hg hs hv ha he
  rw [h0] at hv hp hb
  exact ⟨T,P,Q,D,Z,F,V,A,W,hi,hv,ha,hp,hb⟩

/-- In particular, the damping assumption of the spectral theorem
includes the required half-line measurability. -/
theorem euclidean_operator_example (ho : IsOpen Ω) (hγ : RegularDamping γ)
    (h : Spectral.OperatorExample (laplacian_selfAdjoint ho b)
      (Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b)) γ φ ε) :
    EuclideanOutcome ho b γ φ ε := by
  have hm : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun a b hab => hγ.1 a.property b.property hab
  exact euclidean_operator_example_borel ho hm.measurable h

end Kirchhoff.Weights.Domains
