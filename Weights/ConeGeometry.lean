module

public import Weights.DomainTests
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local inward cones and paths up to the boundary

The apex can be any point in a neighbourhood inside the domain. The same
ball of directions works for every such apex. Two nearby points can
therefore be joined through a common interior point, at a cost bounded by
a fixed multiple of their distance. The time component may lie in any
convex interval, including one of its endpoints.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Metric Filter
open scoped Topology

variable {d : ℕ}

/-- A common open ball of strictly inward velocities near x₀. -/
def LocalCone (x₀ : Space d) (Ω U : Set (Space d)) : Prop :=
  ∃ (v : Space d) (ε : ℝ), 0 < ε ∧
    ∀ x ∈ Ω ∩ ball x₀ ε, ∀ y ∈ ball v ε, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • y ∈ U

/-- Nearby pairs can be joined by two segments in any prescribed
neighbourhood, with a uniform bound on the ratio of lengths. -/
def LocalPaths {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (z : E) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ S ∩ ball z δ, ∀ y ∈ S ∩ ball z δ, ∃ w,
      segment ℝ x w ⊆ S ∩ ball z r ∧ segment ℝ y w ⊆ S ∩ ball z r ∧
      dist x w + dist y w ≤ K * dist x y

end Kirchhoff.Weights.Domains
