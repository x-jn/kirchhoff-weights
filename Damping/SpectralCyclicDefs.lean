module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-!
# A cyclic multiplication model for a positive contraction
-/
noncomputable section
open Set MeasureTheory
namespace Damping.Spectral

/-- The multiplication coordinate takes values in [0,1]. -/
abbrev UnitInterval := Icc (0 : ℝ) 1

/-- A finite scalar measure model for the cyclic subspace of h.
Minimality is stated against every closed invariant subspace containing h. -/
def CyclicFor {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (R : H →L[𝕜] H) (h : H) : Prop :=
  ∃ μ : Measure UnitInterval, IsFiniteMeasure μ ∧
    ∃ U : Lp 𝕜 2 μ →ₗᵢ[𝕜] H,
      (∃ f, U f = h) ∧
      (∀ f, ∃ g : Lp 𝕜 2 μ, R (U f) = U g ∧ ∀ᵐ t ∂μ, g t = (t : ℝ) • f t) ∧
      ∀ P : Submodule 𝕜 H, IsClosed (P : Set H) → h ∈ P →
        (∀ y ∈ P, R y ∈ P) → ∀ f, U f ∈ P

end Damping.Spectral
