module

public import Damping.Decay
public import Damping.GlobalGraph

@[expose] public section

/-!
# Decay and smoothing of the Hilbert evolution

The assertion uses the full interval of damping exponents, including
both endpoints. The spectral gap is only required almost everywhere.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
    {A : H →ₗ.[𝕜] H} {ω : Y → ℝ} {p q : H} {m : ℝ → ℝ} {δ σ : ℝ}

/-- The decay and smoothing conclusion for a specified spectral model. -/
theorem Represents.global_decay_smoothing (hU : Represents A U ω)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m) (hgap : ∀ᵐ y ∂ν, 1 ≤ ω y)
    (hp : InPower U ω (3/4) p) (hq : InPower U ω (1/4) q) :
    ∃ P Q, UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
      ModalEstimate U ω (Powers.power δ σ ∘ ω) m p q P Q ∧
      ∀ t > (0 : ℝ), ∀ a : ℝ, InPower U ω a (P t) ∧ InPower U ω a (Q t) := by
  obtain ⟨u,v,hs,hu,hd,hm⟩ := Damping.global_decay_smoothing hδ hσ hlt hLaw
    hU.1 hU.2.1 hgap (hU.domain_iff.mpr ⟨hp,hq⟩)
  obtain ⟨P,Q,hPQ,hcoord⟩ := hU.lift_coordinates hs hu
  refine ⟨P,Q,hPQ,⟨u,v,hs,hcoord,hd⟩,?_⟩
  intro t ht a
  obtain ⟨hP,hQ⟩ := hcoord t ht.le
  exact ⟨inPower_of_coordinates hP (hm t ht a).1, inPower_of_coordinates hQ (hm t ht a).2⟩

end Damping.Spectral
