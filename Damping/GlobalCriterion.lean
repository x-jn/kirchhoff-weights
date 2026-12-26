module

public import Damping.Statement
public import Damping.OsgoodStieltjes

@[expose] public section

/-!
# The Stieltjes hypothesis as an extended nonnegative integral

The measure of the increasing function is formed after extending it
constantly below one. The value at one is included. The proof allows
constant intervals of either of the two profiles.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping

namespace Osgood

variable {δ W : ℝ → ℝ}

/-- The integral in Theorem 2.1. The `Ici` domain makes values of the
running maximum below one irrelevant. -/
def stieltjesIntegral (δ : ℝ → ℝ) (hW : MonotoneOn W (Ici 1))
    (hc : ContinuousOn W (Ici 1)) : ENNReal :=
  ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (1 / running δ x) ∂(highWeight hW hc).measure

/-- The finite-partition Osgood condition is exactly divergence of the
nonnegative Stieltjes integral. -/
theorem diverges_iff_stieltjes_top (hd : ∀ x ≥ 1, 0 ≤ δ x)
    (hδ : MonotoneOn δ (Ici 1)) (hW : MonotoneOn W (Ici 1))
    (hc : ContinuousOn W (Ici 1)) :
    Diverges W (running δ) ↔ stieltjesIntegral δ hW hc = ⊤ := by
  let ν := (highWeight hW hc).measure
  let f := fun x => 1 / running δ x
  have hm : AEMeasurable (running δ) (ν.restrict (Ici 1)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ici
    have h : Monotone (fun x : Ici (1 : ℝ) => running δ x) :=
      fun x y hxy => running_mono hd x.property y.property hxy
    exact h.measurable
  have hf : AEStronglyMeasurable f (ν.restrict (Ici 1)) :=
    (aemeasurable_const.div hm).aestronglyMeasurable
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν.restrict (Ici 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact (one_div_pos.mpr (running_pos hd hx)).le
  have hiff : IntegrableOn f (Ici 1) ν ↔ stieltjesIntegral δ hW hc < ⊤ :=
    ⟨fun h => (hasFiniteIntegral_iff_ofReal hp).mp h.2,
      fun h => ⟨hf, (hasFiniteIntegral_iff_ofReal hp).mpr h⟩⟩
  rw [diverges_iff_stieltjes hd hδ hW hc]
  change (¬ IntegrableOn f (Ioi 1) ν) ↔ _
  have hsing : ν {1} ≠ ⊤ := by
    dsimp [ν]
    rw [StieltjesFunction.measure_singleton]
    exact ENNReal.ofReal_ne_top
  rw [← integrableOn_Ici_iff_integrableOn_Ioi' (f := f) hsing, hiff,
    lt_top_iff_ne_top, not_not]

end Osgood

variable {γ δ φ : ℝ → ℝ}

/-- Assemble the hypotheses with the Stieltjes integral, without requiring
any differentiability of the profiles. -/
theorem GlobalProfiles.of_stieltjes
    (hγ : Measurable γ) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : Osgood.stieltjesIntegral δ (W := fun x => φ x + δ x)
      (hφ.1.add hδ.1) (hcφ.add hcδ) = ⊤) :
    GlobalProfiles γ δ φ :=
  ⟨hγ, hg, hG, hδ, hcδ, hdom, hφ, hcφ,
    (Osgood.diverges_iff_stieltjes_top hδ.2 hδ.1 (hφ.1.add hδ.1) (hcφ.add hcδ)).mpr hdiv⟩

end Damping
