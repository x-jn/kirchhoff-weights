module

public import Damping.EnergyEvolution
public import Damping.DiniApply

@[expose] public section

/-!
# Energy law under the hypotheses of the unified threshold

The high-frequency order condition supplies the linear bound for the
damping, with no restriction on the spectrum near zero. The identity
and both integrability conclusions hold on either side of the threshold,
up to the lifetime of the given evolution.
-/

noncomputable section
open Set MeasureTheory

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}
  {A : H →ₗ.[𝕜] H} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}
  {γ m : ℝ → ℝ} {p q : H} {P Q : ℝ → H} {J : Set ℝ}

/-- The energy law includes the norm of the velocity on the kernel.
The high-frequency dissipation contains both components. -/
theorem Evolution.energy_law (hs : Evolution U ω (γ ∘ ω) m J p q P Q)
    (hA : Represents A U ω) (hγ : RegularDamping γ) (hm : KirchhoffLaw m)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0) :
    ∃ X W : ℝ → H,
      ContinuousOn X J ∧ ContinuousOn W J ∧
      (∀ t ∈ J, Multiplies U ω (P t) (X t) ∧
        Multiplies U (fun y => Real.sqrt (γ (ω y))) (Q t) (W t)) ∧
      (∀ t ∈ J,
        HasDerivWithinAt (fun r => ‖Q r‖ ^ 2 + Energy.potential m (‖X r‖ ^ 2))
          (-4 * ‖W t‖ ^ 2) J t ∧
        ‖Q t‖ ^ 2 + Energy.potential m (‖X t‖ ^ 2) + 4 * (∫ r in (0 : ℝ)..t, ‖W r‖ ^ 2) =
          ‖q‖ ^ 2 + Energy.potential m (‖X 0‖ ^ 2)) ∧
      MemLp W 2 (volume.restrict J) ∧
      IntegrableOn (fun t => Energy.dissipation ν ω (γ ∘ ω)
        (m (Local.strain ν ω (U (P t)))) (U (P t)) (U (Q t))) J := by
  obtain ⟨hg, hg0, θ, hθ, hq⟩ := hγ
  obtain ⟨hlip, μ, hμ, hμm⟩ := hm
  have hn : ∀ y, 0 ≤ (γ ∘ ω) y := fun y => hg0 _ (hA.2.1 y)
  have hmg := Dini.measurable_damping hg hA.1 hA.2.1
  have hG : 0 ≤ 1 + γ 1 := add_nonneg zero_le_one (hg0 _ zero_le_one)
  have hb : ∀ y, (γ ∘ ω) y ≤ (1 + γ 1) * (1 + ω y) :=
    fun y => Dini.damping_linear_bound hg hg0 hθ hq _ (hA.2.1 y)
  obtain ⟨X, W, hcX, hcW, hXW, hd, he, hi, _⟩ :=
    hs.energy hA hJ hn hmg hG hb hlip.continuousOn hμ hμm
  obtain ⟨hD, _⟩ := hs.dissipation hA hJ hn hmg hG hb hlip.continuousOn hμ hμm
  rw [inter_eq_left.mpr hp] at hi hD
  refine ⟨X, W, hcX, hcW, hXW, ?_, hi, hD⟩
  obtain ⟨_, _, h, _⟩ := hs.modal
  intro t ht
  refine ⟨hd t ht, ?_⟩
  rw [← hs.initial.2]
  exact (he 0 h.start t ht (hp ht)).2

end Damping.Spectral
