module

public import Damping.GlobalUniversal
public import Damping.DecayUniversal
public import Damping.DecaySpectrum

@[expose] public section

/-!
# The Stieltjes criterion and the power damping corollary

The hypotheses use the operator on its Hilbert space. Each theorem
constructs a spectral model and a single pair of physical curves,
then gives uniqueness in every model. The decay estimate in each
model holds for all times off one spectral null set.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m γ ρ φ : ℝ → ℝ}

/-- Global existence, uniqueness and conditional decay. -/
theorem stieltjes_global (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)) (hdom : ∀ x ≥ 1, ρ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running ρ x)
      ∂(Osgood.highWeight (W := fun x => φ x + ρ x)
        (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤)
    (hLaw : KirchhoffLaw m)
    (hdata : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x ^ 3)
        ∂intrinsicMeasure hA hnn p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x)
        ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (γ ∘ ξ) m p q P Q ∧
          (unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
            (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
            ModalEstimate V ξ (γ ∘ ξ) m p q P Q) := by
  have hd : Dini.spectralMoment (intrinsicMeasure hA hnn p) 3 φ +
      Dini.spectralMoment (intrinsicMeasure hA hnn q) 1 φ < ⊤ := by
    simpa only [Dini.spectralMoment, pow_one] using hdata
  obtain ⟨P,Q,hmodel,h⟩ := global_of_stieltjes_independent hA hnn hγ hg hG hρ hcρ hdom
    hφ hcφ hdiv hLaw hd
  refine ⟨P,Q,hmodel,?_⟩
  intro Y inst ν V ξ hV
  obtain ⟨hu,he⟩ := h Y ν V ξ hV
  exact ⟨hu,fun hgap => he ((resolventBelowOne_iff_spectrum hA hnn).mpr hgap)⟩

variable {δ σ : ℝ}

/-- Power damping at and above the threshold, up to and including
half a power. Smoothing concerns both components and all real orders. -/
theorem power_decay (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hgap : unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (Powers.power δ σ ∘ ξ) m p q P Q ∧
        ModalEstimate V ξ (Powers.power δ σ ∘ ξ) m p q P Q ∧
        ∀ t > (0 : ℝ), ∀ a : ℝ, InPower V ξ a (P t) ∧ InPower V ξ a (Q t) :=
  global_decay_smoothing_independent hA hnn ((resolventBelowOne_iff_spectrum hA hnn).mpr hgap)
    hδ hσ hlt hLaw hp hq

end Damping.Spectral
