module

public import Damping.DecayGap
public import Damping.DecayGraph
public import Damping.CyclicPower

@[expose] public section

/-!
# Power damping on a Hilbert space with a spectral gap

The data condition is the intrinsic graph domain. The conclusion uses a
single trajectory at all times and all orders of regularity.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m : ℝ → ℝ} {δ σ : ℝ}

/-- Corollary 2.3 for a nonnegative self-adjoint operator. A bounded
inverse on the real shifts below one suffices. -/
theorem global_decay_smoothing (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hgap : ResolventBelowOne A) (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ)
        (P Q : ℝ → H), Represents A U ω ∧
          UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
          ModalEstimate U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
          ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) := by
  obtain ⟨s,μ,hμ,U,ω,hU⟩ := exists_representation hA hnn
  let _ : ∀ i, IsFiniteMeasure (μ i) := hμ
  obtain ⟨hp',hq'⟩ := hU.domain_iff.mp ((hU.localDomain_iff_intrinsic hA hnn p q).mpr ⟨hp,hq⟩)
  obtain ⟨P,Q,hPQ,he,hsm⟩ := hU.global_decay_smoothing hδ hσ hlt hLaw (hU.gap hgap) hp' hq'
  exact ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,he,hsm⟩

/-- The operator-spectrum formulation on a real Hilbert space. -/
theorem global_decay_smoothing_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →ₗ.[ℝ] E} {p q : E}
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hgap : Kirchhoff.Weights.operatorSpectrum A ⊆ Ici 1) (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ (s : Set E) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ)
        (P Q : ℝ → E), Represents A U ω ∧
          UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
          ModalEstimate U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
          ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) :=
  global_decay_smoothing hA hnn (resolventBelowOne_of_spectrum hgap) hδ hσ hlt hLaw hp hq

end Damping.Spectral
