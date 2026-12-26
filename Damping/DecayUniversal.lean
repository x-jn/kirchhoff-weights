module

public import Damping.DecayOperator
public import Damping.DecaySupport
public import Damping.GlobalCompare
public import Damping.CyclicGraph

@[expose] public section

/-!
# Spectral decay independent of the representation

Only a gap in the given operator is assumed. Every representation
admits a pair of modal curves for the same physical solution with a
time-uniform pointwise bound and with all powers at positive times.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m : ℝ → ℝ} {δ σ : ℝ}

theorem global_decay_smoothing_independent (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hgap : ResolventBelowOne A) (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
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
        ∀ t > (0 : ℝ), ∀ a : ℝ, InPower V ξ a (P t) ∧ InPower V ξ a (Q t) := by
  obtain ⟨s,μ,hμ,U,ω,P,Q,hU,hPQ,_,hsm⟩ :=
    global_decay_smoothing hA hnn hgap hδ hσ hlt hLaw hp hq
  refine ⟨P,Q,⟨s,μ,hμ,U,ω,hU,hPQ⟩,?_⟩
  intro Y inst ν V ξ hV
  have hV' := hV.raise hA hnn hgap
  obtain ⟨hp',hq'⟩ := hV'.domain_iff.mp ((hV'.localDomain_iff_intrinsic hA hnn p q).mpr ⟨hp,hq⟩)
  obtain ⟨R,S,hRS,he,_⟩ := hV'.global_decay_smoothing hδ hσ hlt hLaw
    (Eventually.of_forall fun y => le_max_left (1 : ℝ) (ξ y)) hp' hq'
  have hprofiles := Powers.global_profiles hδ hσ hlt
  have hγ : Measurable (fun r : Ici (0 : ℝ) => Powers.power δ σ r) :=
    hprofiles.1.comp measurable_subtypeVal
  have heq := (hPQ.1.compare_global hRS.1 hU hV' hA hnn hγ hprofiles.2.1 hLaw).2
  have hest : ModalEstimate V ξ (Powers.power δ σ ∘ ξ) m p q P Q :=
    (he.restore hV hA hnn hgap).congr_on
      (fun t ht => (heq t ht).1) (fun t ht => (heq t ht).2)
  have hs := hPQ.1.of_modalEstimate hest hU hV hA hnn
  refine ⟨(hPQ.1.compare_global hs hU hV hA hnn hγ hprofiles.2.1 hLaw).1,hest,?_⟩
  intro t ht a
  exact ⟨(hU.inPower_iff hV hA hnn a _).mp (hsm t ht a).1,
    (hU.inPower_iff hV hA hnn a _).mp (hsm t ht a).2⟩

end Damping.Spectral
