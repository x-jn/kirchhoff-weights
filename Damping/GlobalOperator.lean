module

public import Damping.GlobalGraph
public import Damping.DecayGap
public import Damping.CyclicIntrinsic

@[expose] public section

/-!
# The global theorem for a nonnegative self-adjoint operator

The data are vectors in H. Their high-frequency moments use only the
intrinsic scalar measures, before choosing any spectral coordinates.
A disjoint union of finite spaces gives a model in which the gap on
the spectrum ensures the almost-everywhere lower bound on frequency.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m γ δ φ : ℝ → ℝ}

/-- Theorem 2.1 with no spectral model in the hypotheses.
The last implication concerns the same solution. -/
theorem global_of_stieltjes (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : Osgood.stieltjesIntegral δ (W := fun x => φ x + δ x)
      (hφ.1.add hδ.1) (hcφ.add hcδ) = ⊤)
    (hLaw : KirchhoffLaw m)
    (hdata : Dini.spectralMoment (intrinsicMeasure hA hnn p) 3 φ +
      Dini.spectralMoment (intrinsicMeasure hA hnn q) 1 φ < ⊤) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ)
        (P Q : ℝ → H), Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q ∧
          (ResolventBelowOne A → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
            ModalEstimate U ω (γ ∘ ω) m p q P Q) := by
  obtain ⟨s,μ,hμ,U,ω,hU⟩ := exists_representation hA hnn
  have hd := (hU.hasData_iff_intrinsicMeasure hA hnn hφ.1 p q).mpr hdata
  obtain ⟨P,Q,hPQ,he⟩ := hU.global_of_stieltjes hγ hg hG hδ hcδ hdom hφ hcφ hdiv hLaw hd
  let _ : ∀ i, IsFiniteMeasure (μ i) := hμ
  exact ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,fun hgap => he (hU.gap hgap)⟩

/-- With the ordinary real operator spectrum in the gap condition. -/
theorem global_of_stieltjes_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →ₗ.[ℝ] E} {p q : E}
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : Osgood.stieltjesIntegral δ (W := fun x => φ x + δ x)
      (hφ.1.add hδ.1) (hcφ.add hcδ) = ⊤)
    (hLaw : KirchhoffLaw m)
    (hdata : Dini.spectralMoment (intrinsicMeasure hA hnn p) 3 φ +
      Dini.spectralMoment (intrinsicMeasure hA hnn q) 1 φ < ⊤) :
    ∃ (s : Set E) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ)
        (P Q : ℝ → E), Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q ∧
          (Kirchhoff.Weights.operatorSpectrum A ⊆ Ici 1 → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
            ModalEstimate U ω (γ ∘ ω) m p q P Q) := by
  obtain ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,he⟩ := global_of_stieltjes hA hnn hγ hg hG hδ hcδ
    hdom hφ hcφ hdiv hLaw hdata
  exact ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,fun hgap => he (resolventBelowOne_of_spectrum hgap)⟩

end Damping.Spectral
