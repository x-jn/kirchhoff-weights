module

public import Damping.GlobalUniform

@[expose] public section

/-!
# Uniform decay and smoothing for power damping

The estimate works simultaneously for all coefficients and exponents
with a common linear growth bound. For each fixed δ one can take G = δ
on the whole interval 1/4 ≤ σ ≤ 1/2 by Powers.power_global_input.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

universe uK uH vY

variable {μ G : ℝ}

/-- A single exponent covers the two endpoints and all intermediate powers. -/
theorem power_decay_uniform (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ κ₁ > (0 : ℝ), ∀ (𝕜 : Type uK) (H : Type uH) [RCLike 𝕜] [NormedAddCommGroup H]
      [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →ₗ.[𝕜] H)
      (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (δ σ : ℝ) (m : ℝ → ℝ) (p q : H),
      unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
      0 < δ → 1/4 ≤ σ → σ ≤ 1/2 → (∀ x ≥ 0, δ * x ^ (2*σ) ≤ G * (1+x)) →
      LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) →
      (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤ →
      (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤ →
      ∃ P Q : ℝ → H,
        (∃ (s : Set H) (τ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (τ i)) ∧
          ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure τ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
            Represents A U ω ∧ UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q) ∧
        (∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
          (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
          UniqueEvolution V ξ (Powers.power δ σ ∘ ξ) m p q P Q ∧
          ∀ t > (0 : ℝ), ∀ a : ℝ, InPower V ξ a (P t) ∧ InPower V ξ a (Q t)) ∧
        ∃ C > (0 : ℝ), ∀ (Y : Type vY) [MeasurableSpace Y] (ν : Measure Y)
          (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
          ∀ u v, Local.IsSolution ν ξ (Powers.power δ σ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v →
          ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
            ‖ξ y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
              C * Real.exp (-κ₁ * (δ * ξ y ^ (2*σ)) * t) *
                (‖ξ y • V p y‖ ^ 2 + ‖V q y‖ ^ 2) := by
  refine ⟨Modal.decayRate μ G,Modal.decayRate_pos hμ hG,?_⟩
  intro 𝕜 H instK instH instI instC A hA hnn δ σ m p q hgap hδ hσ hlt hgG hm hμm hp hq
  have hLaw : KirchhoffLaw m := ⟨hm,μ,hμ,hμm⟩
  obtain ⟨P,Q,⟨s,τ,hτ,U,ω,hU,hPQ⟩,hall⟩ := power_decay hA hnn hgap hδ hσ hlt hLaw hp hq
  refine ⟨P,Q,⟨s,τ,hτ,U,ω,hU,hPQ⟩,?_,?_⟩
  · intro Y inst ν V ξ hV
    obtain ⟨hu,_,hsm⟩ := hall Y ν V ξ hV
    exact ⟨hu,hsm⟩
  let _ : ∀ i, IsFiniteMeasure (τ i) := hτ
  have hres := (resolventBelowOne_iff_spectrum hA hnn).mpr hgap
  have hD := (hU.localDomain_iff_intrinsic hA hnn p q).mpr ⟨hp,hq⟩
  obtain ⟨u,v,hs,_⟩ := hPQ.1.modal
  have hprofiles := Powers.global_profiles hδ hσ hlt
  have hfloor : ∃ η > (0 : ℝ), ∀ᵐ y ∂DirectSum.measure τ,
      1 ≤ ω y ∧ η ≤ Powers.power δ σ (ω y) := by
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hU.gap hres] with y hy
    exact ⟨hy,(Powers.minorant_floor hδ.le hy).trans (hprofiles.2.2.2.2.2.1 _ hy)⟩
  obtain ⟨K,M,hc⟩ := variationControl_of_profiles hprofiles hm hμ hμm
    hU.1 hU.2.1 hD (Dini.zero_weight hU.1 hD) hs hfloor
  exact hU.decay_in_all_models hA hnn hres hμ hG (hprofiles.1.comp measurable_subtypeVal)
    hprofiles.2.1 hgG hLaw hs hc

end Damping.Spectral
