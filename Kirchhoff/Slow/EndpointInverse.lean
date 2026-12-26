module

public import Kirchhoff.Slow.SplitInverse
public import Kirchhoff.Slow.Endpoint

@[expose] public section

/-!
# Inversion on a fixed four-dimensional section

On a connecting orbit the two limits may have different adapted bases.
This statement is at fixed detuning. In particular its operator norm
can depend on the chosen detuning, marks and physical coordinates.
-/

noncomputable section
open Filter Function
open scoped Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.Endpoint

variable {A : ℤ → Matrix₄} {T T₁ T₂ : Matrix₄}

/-- The basis of a split endpoint maps physical to adapted coordinates. -/
theorem Split.end_of_tendsto (ht : Split T) {l : Filter ℤ}
    (hA : Tendsto A l (𝓝 T)) : SplitInverse.SaddleEnd A l := by
  obtain ⟨E,U,S,hu,hs,hd⟩ := ht
  refine ⟨T,E.symm,U,S,hA,hu,hs,?_⟩
  intro x
  simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply]
    using hd (E.symm x)

/-- From two split ends and the tangent test to a quantitative bounded inverse. -/
theorem NoKernel.hasInverse (hk : NoKernel A)
    (h₁ : Tendsto A atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto A atTop (𝓝 T₂)) (s₂ : Split T₂) :
    ∃ K : ℝ, 0 < K ∧ Bilateral.HasInverse A (fun _ ↦ 1) K :=
  SplitInverse.uniform_inverse (s₁.end_of_tendsto h₁) (s₂.end_of_tendsto h₂) hk

/-- The inverse with both its operator and inverse continuous. -/
theorem NoKernel.equiv (hk : NoKernel A)
    (h₁ : Tendsto A atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto A atTop (𝓝 T₂)) (s₂ : Split T₂) :
    ∃ G : (ℤ →ᵇ Phase) ≃L[ℝ] (ℤ →ᵇ Phase), ∀ (b : ℤ →ᵇ Phase) (k : ℤ),
      G b (k+1) = A k (G b k) + b (k+1) :=
  SplitInverse.bounded_inverse (s₁.end_of_tendsto h₁) (s₂.end_of_tendsto h₂) hk

/-- For a repeated endpoint hyperbolicity already implies the kernel test. -/
theorem Split.constant_hasInverse (ht : Split T) :
    ∃ K : ℝ, 0 < K ∧ Bilateral.HasInverse (fun _ ↦ T) (fun _ ↦ 1) K := by
  have hk : NoKernel (fun _ ↦ T) := by
    obtain ⟨E,U,S,hu,hs,hd⟩ := ht
    refine SplitInverse.constant_kernel (T := T) E.symm hu hs ?_
    intro x
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply]
      using hd (E.symm x)
  exact hk.hasInverse tendsto_const_nhds ht tendsto_const_nhds ht

end Kirchhoff.Slow.Endpoint
