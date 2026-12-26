module

public import Damping.SpectralAssembly
public import Damping.SpectralResolvent
public import Damping.Cyclic

@[expose] public section

/-!
# Multiplication theorem for nonnegative self-adjoint operators

The construction uses finite-dimensional compressions of the resolvent
on cyclic subspaces. The resulting measure is a disjoint sum of finite
measures. Its scalar field is the scalar field of the original space.
-/

noncomputable section
open Set MeasureTheory

namespace Damping.Spectral
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →ₗ.[𝕜] H}

/-- A fixed coordinate function suffices, even with arbitrary multiplicity. -/
theorem representation_grid (hA : IsSelfAdjoint A) (h : Nonnegative A) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ), Represents A U (grid s) := by
  obtain ⟨R, hpos, hnorm, hinj, -, hgraph⟩ := exists_resolvent hA h
  exact representation_of_cyclic hpos hinj hgraph (Damping.Cyclic.cyclicFor hpos hnorm)

/-- The full unbounded graph is carried onto a multiplication graph
by a surjective isometry. The frequency is measurable and nonnegative. -/
theorem exists_representation (hA : IsSelfAdjoint A) (h : Nonnegative A) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
        Represents A U ω := by
  obtain ⟨s, μ, hfin, U, hU⟩ := representation_grid hA h
  exact ⟨s, μ, hfin, U, grid s, hU⟩

end Damping.Spectral
