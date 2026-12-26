module

import Solution

open Damping.Spectral MeasureTheory

theorem unrestricted_spectral_graph {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H)
    (hs : IsSelfAdjoint A) (hp : Nonnegative A) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (Damping.DirectSum.measure μ))
        (ω : (Σ _ : s, UnitInterval) → ℝ),
        Measurable ω ∧ (∀ y, 0 ≤ ω y) ∧
        ∀ x z : H, (x,z) ∈ A.graph ↔
          ∀ᵐ y ∂Damping.DirectSum.measure μ, U z y = ω y ^ 2 • U x y :=
  exists_representation hs hp

#print axioms Damping.Spectral.exists_representation
#print axioms unrestricted_spectral_graph
