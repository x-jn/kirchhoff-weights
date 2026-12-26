module

import Solution

/-!
# Acceptance tests for the uniform decay exponent

Fix the Kirchhoff floor and the damping growth constant before choosing
the space, operator, nonlinear law, or data. Require the same prefactor
in every representation, with a single full measure set for all times.
-/

open Set MeasureTheory

namespace Damping.Spectral.UniformChecks

universe uK uH vY

theorem common_exponent {μ G : ℝ} (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ κ₁ > (0 : ℝ), ∀ (𝕜 : Type uK) (H : Type uH) [RCLike 𝕜] [NormedAddCommGroup H]
      [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H)
      (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (γ ρ φ m : ℝ → ℝ) (p q : H),
      Measurable (fun x : Ici (0 : ℝ) => γ x) → (∀ x ≥ 0, 0 ≤ γ x) →
      (∀ x ≥ 0, γ x ≤ G * (1+x)) →
      ∀ (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)), (∀ x ≥ 1, ρ x ≤ γ x) →
      ∀ (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1)),
      (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running ρ x)
        ∂(Osgood.highWeight (W := fun x => φ x + ρ x)
          (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤ →
      LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) →
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x ^ 3)
        ∂intrinsicMeasure hA hnn p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x)
        ∂intrinsicMeasure hA hnn q) < ⊤ →
      unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
      (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
      ∃ (P Q : ℝ → H) (C : ℝ), 0 < C ∧ ∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (γ ∘ ξ) m p q P Q ∧
        ∃ u v, Local.IsSolution ν ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v ∧
          (∀ t ≥ 0, ⇑(V (P t)) =ᵐ[ν] u t ∧ ⇑(V (Q t)) =ᵐ[ν] v t) ∧
          ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
            ‖ξ y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
              C * Real.exp (-κ₁ * γ (ξ y) * t) *
                (‖ξ y • V p y‖ ^ 2 + ‖V q y‖ ^ 2) := by
  obtain ⟨κ₁,hκ,hu⟩ := stieltjes_global_uniform hμ hG
  refine ⟨κ₁,hκ,?_⟩
  intro 𝕜 H instK instH instI instC A hA hnn γ ρ φ m p q hγ hg hgG hρ hcρ hdom
    hφ hcφ hdiv hm hμm hdata hgap hfloor
  obtain ⟨P,Q,_,hall,hdec⟩ := hu 𝕜 H A hA hnn γ ρ φ m p q hγ hg hgG hρ hcρ hdom
    hφ hcφ hdiv hm hμm hdata
  obtain ⟨C,hC,hbound⟩ := hdec hgap hfloor
  refine ⟨P,Q,C,hC,?_⟩
  intro Y inst ν V ξ hV
  have hs := hall Y ν V ξ hV
  obtain ⟨u,v,huv,hcoord⟩ := hs.1.modal
  exact ⟨hs,u,v,huv,hcoord,hbound Y ν V ξ hV u v huv⟩

/-- One exponent works for all powers in the closed range and all
positive damping strengths up to the common growth bound. -/
theorem power_family {μ G : ℝ} (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ κ₁ > (0 : ℝ), ∀ (H : Type uH) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →ₗ.[ℝ] H)
      (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (δ σ : ℝ) (m : ℝ → ℝ) (p q : H),
      Kirchhoff.Weights.operatorSpectrum A ⊆ Ici 1 →
      0 < δ → δ ≤ G → 1/4 ≤ σ → σ ≤ 1/2 →
      LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) →
      (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤ →
      (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤ →
      ∃ (P Q : ℝ → H) (C : ℝ), 0 < C ∧ ∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (fun y => δ * ξ y ^ (2*σ)) m p q P Q ∧
        (∀ t > (0 : ℝ), ∀ a : ℝ, InPower V ξ a (P t) ∧ InPower V ξ a (Q t)) ∧
        ∀ u v, Local.IsSolution ν ξ (fun y => δ * ξ y ^ (2*σ)) m (Ici 0) 0 (V p) (V q) u v →
          ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
            ‖ξ y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
              C * Real.exp (-κ₁ * (δ * ξ y ^ (2*σ)) * t) *
                (‖ξ y • V p y‖ ^ 2 + ‖V q y‖ ^ 2) := by
  obtain ⟨κ₁,hκ,hu⟩ := power_decay_uniform hμ hG
  refine ⟨κ₁,hκ,?_⟩
  intro H instH instI instC A hA hnn δ σ m p q hgap hδ hδG hσ hlt hm hμm hp hq
  have hgap' : unboundedSpectrum A ⊆ (fun r : ℝ => (r : ℝ)) '' Ici 1 := by
    rw [unboundedSpectrum_real]
    exact fun r hr => ⟨r,hgap hr,rfl⟩
  have hg (x : ℝ) (hx : 0 ≤ x) : δ * x ^ (2*σ) ≤ G * (1+x) :=
    ((Powers.power_global_input hδ hσ hlt).2.1 x hx).2.trans
      (mul_le_mul_of_nonneg_right hδG (by positivity))
  obtain ⟨P,Q,_,hall,C,hC,hbound⟩ :=
    hu ℝ H A hA hnn δ σ m p q hgap' hδ hσ hlt hg hm hμm hp hq
  refine ⟨P,Q,C,hC,?_⟩
  intro Y inst ν V ξ hV
  obtain ⟨he,hsm⟩ := hall Y ν V ξ hV
  exact ⟨he,hsm,hbound Y ν V ξ hV⟩

#print axioms common_exponent
#print axioms power_family
#print axioms Damping.Spectral.stieltjes_global_uniform
#print axioms Damping.Spectral.power_decay_uniform
#print axioms Damping.uniform_decay_of_stieltjes
#print axioms Damping.VariationControl.decay
#print axioms Damping.Spectral.Represents.same_strain
#print axioms Damping.Spectral.Represents.decay_in_all_models

end Damping.Spectral.UniformChecks
