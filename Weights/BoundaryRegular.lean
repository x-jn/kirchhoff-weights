module

public import Weights.DomainLaplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Local square integrability of spatial jets

The derivatives here are ordinary derivatives of the smooth interior
representative. The parameter may contain time, tangential displacement
or both. The L² condition records smooth dependence as an L² class.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered coordinate derivatives, with the leftmost index outermost. -/
def partialWord : List (Fin d) → (Space d → ℝ) → Space d → ℝ
  | [], f => f
  | i :: w, f => partialD i (partialWord w f)

/-- Smooth dependence in local L², linked to a pointwise representative.
The exceptional null set may depend on the parameter. -/
def L2Plot (U : Set (Space d)) (S : Set E) (f : E → Space d → ℝ) : Prop :=
  ∃ F : E → H U, ContDiffOn ℝ ∞ F S ∧ ∀ p ∈ S, f p =ᵐ[μ U] F p

end Kirchhoff.Weights.Domains
