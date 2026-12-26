module

public import Damping.GlobalUniformRate
public import Damping.GlobalEndpoint
public import Damping.DichotomyBorel

@[expose] public section

/-!
# Variation bounds and uniform rates on the spectral space

The rate is fixed before the measure space, the damping, the law, the
data and the solution. Only the restriction of the damping to nonnegative
frequencies is required to be Borel.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace Damping

universe uY uE

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω : Y → ℝ} {μ G : ℝ}
    {m γ ρ φ : ℝ → ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

theorem variationControl_of_stieltjes (hμ : 0 < μ) (hG : 0 ≤ G)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hgG : ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)) (hdom : ∀ x ≥ 1, ρ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running ρ x)
      ∂(Osgood.highWeight (W := fun x => φ x + ρ x)
        (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμm : ∀ x ≥ 0, μ ≤ m x)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v)
    (hgap : ∀ᵐ y ∂ν, 1 ≤ ω y) (hfloor : ∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) :
    ∃ (K : ℝ≥0) (M : ℝ), VariationControl μ m
      (fun t => Local.strain ν ω (u t)) (fun t => Local.strainRate ν ω (u t) (v t)) K M := by
  let γ' := fun x : ℝ => γ (max 0 x)
  have agree (x : ℝ) (hx : 0 ≤ x) : γ' x = γ x := congrArg γ (max_eq_right hx)
  have heq : γ' ∘ ω = γ ∘ ω := funext fun y => agree _ (hω y)
  rw [← Osgood.stieltjesIntegral_eq_Ioi] at hdiv
  have hprofiles : GlobalProfiles γ' ρ φ :=
    GlobalProfiles.of_stieltjes (Dichotomy.measurable_clamped hγ)
      (fun x hx => (hg x hx).trans (agree x hx).ge)
      ⟨G,hG,fun x hx => (agree x hx).le.trans (hgG x hx)⟩ hρ hcρ
      (fun x hx => (hdom x hx).trans (agree x (zero_le_one.trans hx)).ge) hφ hcφ hdiv
  rw [← heq] at hs
  obtain ⟨η,hη,hηρ⟩ := hfloor
  refine variationControl_of_profiles hprofiles hm hμ hμm hmω hω hD hdata hs ⟨η,hη,?_⟩
  filter_upwards [hgap] with y hy
  exact ⟨hy,(hηρ _ hy).trans ((hdom _ hy).trans (agree _ (hω y)).ge)⟩

/-- The exponent precedes all the spectral and nonlinear data, while
the prefactor may depend on the chosen trajectory. -/
theorem uniform_decay_of_stieltjes (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ κ₁ > (0 : ℝ), ∀ (Y : Type uY) (E : Type uE) [MeasurableSpace Y]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : Measure Y) (ω : Y → ℝ)
      (γ ρ φ m : ℝ → ℝ) (u₀ v₀ : Y → E) (u v : ℝ → Y → E),
      Measurable (fun x : Ici (0 : ℝ) => γ x) → (∀ x ≥ 0, 0 ≤ γ x) →
      (∀ x ≥ 0, γ x ≤ G * (1+x)) →
      ∀ (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)), (∀ x ≥ 1, ρ x ≤ γ x) →
      ∀ (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1)),
      (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running ρ x)
        ∂(Osgood.highWeight (W := fun x => φ x + ρ x)
          (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤ →
      LocallyLipschitzOn (Ici 0) m → (∀ x ≥ 0, μ ≤ m x) →
      Measurable ω → (∀ y, 0 ≤ ω y) →
      Local.InDomain ν ω u₀ v₀ → HasData ν ω φ u₀ v₀ →
      Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v →
      (∀ᵐ y ∂ν, 1 ≤ ω y) → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) →
      ∃ C > (0 : ℝ), ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
        ‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
          C * Real.exp (-κ₁ * γ (ω y) * t) * (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2) := by
  refine ⟨Modal.decayRate μ G,Modal.decayRate_pos hμ hG,?_⟩
  intro Y E instY instE instI ν ω γ ρ φ m u₀ v₀ u v hγ hg hgG hρ hcρ hdom hφ hcφ
    hdiv hm hμm hmω hω hD hdata hs hgap hfloor
  obtain ⟨K,M,h⟩ := variationControl_of_stieltjes hμ hG hγ hg hgG hρ hcρ hdom hφ hcφ
    hdiv hm hμm hmω hω hD hdata hs hgap hfloor
  have hc₀ := hμ.le.trans (h.floor 0 (mem_Ici.mpr le_rfl))
  exact ⟨_,Modal.prefactor_pos hμ hc₀ M,h.decay hμ hG
    (Eventually.of_forall fun y => ⟨hg _ (hω y),hgG _ (hω y)⟩) hs
    (fun _ _ => rfl) (hgap.mono fun _ hy hlt => (hy.not_gt hlt).elim)⟩

end Damping
