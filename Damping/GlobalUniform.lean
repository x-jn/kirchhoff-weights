module

public import Damping.GlobalResults
public import Damping.GlobalUniformTransfer
public import Damping.GlobalUniformVariation

@[expose] public section

/-!
# The uniform exponent in the global Stieltjes theorem

The only quantities fixed before the exponent are μ and G. Existence
and physical uniqueness hold without a gap. Under the two lower bounds
the prefactor may depend on the solution. One prefactor works for all
realizations and all modal representatives that solve the equations.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

universe uK uH vY

variable {μ G : ℝ}

/-- Theorem on global existence with a rate uniform over operators,
damping profiles, admissible Kirchhoff laws, and data. -/
theorem stieltjes_global_uniform (hμ : 0 < μ) (hG : 0 ≤ G) :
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
      ∃ P Q : ℝ → H,
        (∃ (s : Set H) (τ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (τ i)) ∧
          ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure τ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
            Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q) ∧
        (∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
          (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
          UniqueEvolution V ξ (γ ∘ ξ) m p q P Q) ∧
        (unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
          (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
          ∃ C > (0 : ℝ), ∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
            (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
            ∀ u v, Local.IsSolution ν ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v →
            ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
              ‖ξ y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
                C * Real.exp (-κ₁ * γ (ξ y) * t) *
                  (‖ξ y • V p y‖ ^ 2 + ‖V q y‖ ^ 2)) := by
  refine ⟨Modal.decayRate μ G,Modal.decayRate_pos hμ hG,?_⟩
  intro 𝕜 H instK instH instI instC A hA hnn γ ρ φ m p q hγ hg hgG hρ hcρ hdom
    hφ hcφ hdiv hm hμm hdata
  have hLaw : KirchhoffLaw m := ⟨hm,μ,hμ,hμm⟩
  obtain ⟨P,Q,⟨s,τ,hτ,U,ω,hU,hPQ⟩,hall⟩ := stieltjes_global hA hnn hγ hg
    ⟨G,hG,hgG⟩ hρ hcρ hdom hφ hcφ hdiv hLaw hdata
  refine ⟨P,Q,⟨s,τ,hτ,U,ω,hU,hPQ⟩,?_,?_⟩
  · intro Y inst ν V ξ hV
    exact (hall Y ν V ξ hV).1
  intro hgap hfloor
  let _ : ∀ i, IsFiniteMeasure (τ i) := hτ
  have hres := (resolventBelowOne_iff_spectrum hA hnn).mpr hgap
  have hd := (hU.hasData_iff_intrinsicMeasure hA hnn hφ.1 p q).mpr (by
    simpa only [Dini.spectralMoment,pow_one] using hdata)
  have hD := Dini.domain_of_data hU.1 hU.2.1 (Lp.memLp _) (Lp.memLp _) hφ.2 hd
  obtain ⟨u,v,hs,_⟩ := hPQ.1.modal
  obtain ⟨K,M,hc⟩ := variationControl_of_stieltjes hμ hG hγ hg hgG hρ hcρ hdom hφ hcφ
    hdiv hm hμm hU.1 hU.2.1 hD hd hs (hU.gap hres) hfloor
  exact hU.decay_in_all_models hA hnn hres hμ hG hγ hg hgG hLaw hs hc

end Damping.Spectral
