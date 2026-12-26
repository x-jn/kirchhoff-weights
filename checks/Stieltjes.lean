module

import Solution

/-! # The open Stieltjes endpoint and the closed data endpoint -/

open MeasureTheory Set Damping

theorem stieltjes_as_printed {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ν : Measure Y} {ω : Y → ℝ} {m γ δ φ : ℝ → ℝ} {u₀ v₀ : Y → E}
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running δ x)
      ∂(Osgood.highWeight (hφ.1.add hδ.1) (hcφ.add hcδ)).measure) = ⊤)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀)
    (hdata : IntegrableOn (fun y => ω y * Real.exp (φ (ω y)) *
      (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    ∃ u v, Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z, Local.IsSolution ν ω (γ ∘ ω) m J 0 u₀ v₀ w z →
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      ((∀ᵐ y ∂ν, 1 ≤ ω y) → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
        Decay ν ω (γ ∘ ω) u₀ v₀ u v) := by
  apply global_of_stieltjes hγ hg hG hδ hcδ hdom hφ hcφ _ hLaw hmω hω hD hdata
  exact top_unique (hdiv.ge.trans (lintegral_mono_set Ioi_subset_Ici_self))

#print axioms Damping.global_of_profiles
#print axioms Damping.global_of_stieltjes
#print axioms stieltjes_as_printed
