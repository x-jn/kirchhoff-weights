module

public import Damping.GlobalOperator
public import Damping.GlobalEndpoint
public import Damping.GlobalCompare
public import Damping.DecaySupport

@[expose] public section

/-!
# Global evolution before the choice of spectral coordinates

The same pair of curves works in all representations. If the spectrum
has a gap and the minorant has a positive floor, the estimate in each
model has a single exceptional set for all times.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m γ δ φ : ℝ → ℝ}

/-- The Stieltjes criterion uses the open tail. The weighted data
condition includes a possible spectral atom at one. -/
theorem global_of_stieltjes_independent (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running δ x)
      ∂(Osgood.highWeight (W := fun x => φ x + δ x)
        (hφ.1.add hδ.1) (hcφ.add hcδ)).measure) = ⊤)
    (hLaw : KirchhoffLaw m)
    (hdata : Dini.spectralMoment (intrinsicMeasure hA hnn p) 3 φ +
      Dini.spectralMoment (intrinsicMeasure hA hnn q) 1 φ < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (γ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (γ ∘ ξ) m p q P Q ∧
          (ResolventBelowOne A → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
            ModalEstimate V ξ (γ ∘ ξ) m p q P Q) := by
  rw [← Osgood.stieltjesIntegral_eq_Ioi] at hdiv
  obtain ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,_⟩ := global_of_stieltjes hA hnn hγ hg hG hδ hcδ hdom
    hφ hcφ hdiv hLaw hdata
  refine ⟨P,Q,⟨s,μ,hμ,U,ω,hU,hPQ⟩,?_⟩
  intro Y inst ν V ξ hV
  have hd := (hV.hasData_iff_intrinsicMeasure hA hnn hφ.1 p q).mpr hdata
  obtain ⟨R,S,hRS,_⟩ := hV.global_of_stieltjes hγ hg hG hδ hcδ hdom hφ hcφ hdiv hLaw hd
  refine ⟨(hPQ.1.compare_global hRS.1 hU hV hA hnn hγ hg hLaw).1,?_⟩
  intro hgap hfloor
  have hV' := hV.raise hA hnn hgap
  have hd' := (hV'.hasData_iff_intrinsicMeasure hA hnn hφ.1 p q).mpr hdata
  obtain ⟨R',S',hRS',he⟩ := hV'.global_of_stieltjes hγ hg hG hδ hcδ hdom hφ hcφ
    hdiv hLaw hd'
  have ha := he (Eventually.of_forall fun y => le_max_left (1 : ℝ) (ξ y)) hfloor
  have heq := (hPQ.1.compare_global hRS'.1 hU hV' hA hnn hγ hg hLaw).2
  exact (ha.restore hV hA hnn hgap).congr_on
    (fun t ht => (heq t ht).1) (fun t ht => (heq t ht).2)

end Damping.Spectral
