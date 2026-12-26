module

public import Damping.GlobalUniformRate
public import Damping.GlobalIndependent
public import Damping.DecaySupport

@[expose] public section

/-!
# One prefactor for all spectral representations

Choose the bound on the scalar strain variation in any one model
that realizes the spectral gap almost everywhere. The common physical
solution determines the strain on every model. The variation bound
can consequently be used without changing either decay constant.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {τ : Measure Z}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 τ}
    {A : H →ₗ.[𝕜] H} {ω : Y → ℝ} {ξ : Z → ℝ} {p q : H}
    {m γ : ℝ → ℝ} {u v : ℝ → Y → 𝕜} {w z : ℝ → Z → 𝕜}

/-- The two realizations have the very same strain function on the
forward interval, even if the choice of modal representatives differs. -/
theorem Represents.same_strain (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : KirchhoffLaw m)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 (U p) (U q) u v)
    (ht : Local.IsSolution τ ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) w z) :
    EqOn (fun t => Local.strain ν ω (u t)) (fun t => Local.strain τ ξ (w t)) (Ici 0) := by
  obtain ⟨P,Q,hPQ,hUcoord⟩ := hU.lift hs ordConnected_Ici
  obtain ⟨R,S,hRS,hVcoord⟩ := hV.lift ht ordConnected_Ici
  intro t h
  have he := hPQ.independent hRS hU hV hA hnn hγ hg hm ordConnected_Ici
    ordConnected_Ici h h h
  change Local.strain ν ω (u t) = Local.strain τ ξ (w t)
  rw [strain_eq_integral hU.1 (hUcoord t h).1, strain_eq_integral hV.1 (hVcoord t h).1,
    hU.scalarMeasure_eq hV hA hnn (P t),he.1]

universe vY

variable {μ G M : ℝ} {K : ℝ≥0} {S' : ℝ → ℝ}

/-- The prefactor is chosen before the second measure space or
representatives. The rate only uses the bounds μ and G. -/
theorem Represents.decay_in_all_models (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (hgap : ResolventBelowOne A)
    (hμ : 0 < μ) (hG : 0 ≤ G) (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r))
    (hg : ∀ r ≥ 0, 0 ≤ γ r) (hgG : ∀ r ≥ 0, γ r ≤ G * (1+r))
    (hm : KirchhoffLaw m)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 (U p) (U q) u v)
    (hc : VariationControl μ m (fun t => Local.strain ν ω (u t)) S' K M) :
    ∃ C > (0 : ℝ), ∀ (Z : Type vY) [MeasurableSpace Z] (τ : Measure Z)
      (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 τ) (ξ : Z → ℝ), Represents A V ξ →
      ∀ w z, Local.IsSolution τ ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) w z →
      ∀ᵐ y ∂τ, ∀ t ≥ (0 : ℝ),
        ‖ξ y • w t y‖ ^ 2 + ‖z t y‖ ^ 2 ≤
          C * Real.exp (-Modal.decayRate μ G * γ (ξ y) * t) *
            (‖ξ y • V p y‖ ^ 2 + ‖V q y‖ ^ 2) := by
  have hc₀ := hμ.le.trans (hc.floor 0 (mem_Ici.mpr le_rfl))
  refine ⟨_,Modal.prefactor_pos hμ hc₀ M,?_⟩
  intro Z inst τ V ξ hV w z ht
  have hξ := hV.2.1
  have hS := hU.same_strain hV hA hnn hγ hg hm hs ht
  refine hc.decay hμ hG
    (Eventually.of_forall fun y => ⟨hg _ (hξ y),hgG _ (hξ y)⟩) ht hS ?_
  filter_upwards [hV.zero_below_one hA hnn hgap p,hV.zero_below_one hA hnn hgap q]
    with y hp hq
  exact fun hy => ⟨hp hy,hq hy⟩

end Damping.Spectral
