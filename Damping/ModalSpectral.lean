module

public import Damping.ModalKirchhoff
public import Damping.ModalDecay

@[expose] public section

/-!
# Uniform spectral estimates along a solution

The exceptional null set is chosen once, prior to selecting the terminal
time of any compact subinterval. No frequency cut is used for the
continuation bound. For the high-frequency estimate the single constant
κ depends only on the growth constant and the positive Kirchhoff floor.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω γ : Y → ℝ} {m S S' : ℝ → ℝ}
    {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {J : Set ℝ}
    {μ G κ M : ℝ} {K : ℝ≥0}

private theorem finite_mode {b : ℝ} {η : Y}
    (hS : EqOn S (fun t => Local.strain ν ω (u t)) J)
    (hmode : Local.IsModal J 0 (ω η) (γ η)
      (fun t => m (Local.strain ν ω (u t))) (u₀ η) (v₀ η)
      (fun t => u t η) (fun t => v t η))
    (hsub : Icc 0 b ⊆ J) :
    Local.IsModal (Icc 0 b) 0 (ω η) (γ η) (fun t => m (S t))
      (u₀ η) (v₀ η) (fun t => u t η) (fun t => v t η) := by
  refine ⟨hmode.initialU, hmode.initialV, ?_, ?_⟩
  · exact fun t ht => (hmode.du t (hsub ht)).mono hsub
  · intro t ht
    rw [hS (hsub ht)]
    exact (hmode.dv t (hsub ht)).mono hsub

/-- The all-frequency bound for the continuation argument with one common null set. -/
theorem energy_ae (hsol : Local.IsSolution ν ω γ m J 0 u₀ v₀ u v)
    (hμ : 0 < μ) (hγ : ∀ᵐ η ∂ν, 0 ≤ γ η)
    (hS : EqOn S (fun t => Local.strain ν ω (u t)) J)
    (hm : LipschitzOnWith K m (S '' J)) (hcμ : ∀ t ∈ J, μ ≤ m (S t))
    (hS' : ContinuousOn S' J) (hSd : ∀ t ∈ J, HasDerivWithinAt S (S' t) J t) :
    ∀ᵐ η ∂ν, ∀ b : ℝ, 0 ≤ b → Icc 0 b ⊆ J →
      energy (m (S b)) (ω η • u b η) (v b η) ≤
        energy (m (S 0)) (ω η • u₀ η) (v₀ η) * Real.exp (variation K 0 S' b / μ) := by
  refine (hsol.modes.and hγ).mono ?_
  rintro η ⟨hmode, hγ₀⟩ b hb hsub
  have ho := finite_mode (ν := ν) (ω := ω) (γ := γ) (m := m)
    (u := u) (v := v) (u₀ := u₀) (v₀ := v₀) (η := η) hS hmode hsub
  exact energy_kirchhoff (ω := ω η) (γ := γ η) (m := m) (S := S) (S' := S')
    (u := fun t => u t η) (v := fun t => v t η) (u₀ := u₀ η) (v₀ := v₀ η) hb hμ hγ₀ (hm.mono (image_mono hsub))
    (fun t ht => hcμ t (hsub ht)) (hS'.mono hsub)
    (fun t ht => (hSd t (hsub ht)).mono hsub) ho

/-- The high-frequency estimate simultaneously for all compact initial subintervals. -/
theorem one_frequency_ae (hsol : Local.IsSolution ν ω γ m J 0 u₀ v₀ u v)
    (hμ : 0 < μ) (hG : 0 ≤ G) (hγ : ∀ᵐ η ∂ν, 0 ≤ γ η ∧ γ η ≤ G * (1 + ω η))
    (hS : EqOn S (fun t => Local.strain ν ω (u t)) J)
    (hm : LipschitzOnWith K m (S '' J)) (hcμ : ∀ t ∈ J, μ ≤ m (S t))
    (hS' : ContinuousOn S' J) (hSd : ∀ t ∈ J, HasDerivWithinAt S (S' t) J t)
    (hκ : 0 ≤ κ) (hsmall : κ * (2 * G) ≤ Real.sqrt μ / 2)
    (hdamp : κ * (3 + 4 * (2 * G) ^ 2 / μ) ≤ 4) :
    ∀ᵐ η ∂ν, 1 ≤ ω η → ∀ b : ℝ, 0 ≤ b → Icc 0 b ⊆ J →
      energy (m (S b)) (ω η • u b η) (v b η) ≤
        3 * energy (m (S 0)) (ω η • u₀ η) (v₀ η) *
          Real.exp (2 / μ * variation K 0 S' b - 2 * κ / 3 * γ η * b) := by
  refine (hsol.modes.and hγ).mono ?_
  rintro η ⟨hmode, hγ₀, hγ₁⟩ hω b hb hsub
  have ho := finite_mode (ν := ν) (ω := ω) (γ := γ) (m := m)
    (u := u) (v := v) (u₀ := u₀) (v₀ := v₀) (η := η) hS hmode hsub
  have h := one_frequency_kirchhoff (ω := ω η) (γ := γ η) (m := m) (S := S) (S' := S')
    (u := fun t => u t η) (v := fun t => v t η) (u₀ := u₀ η) (v₀ := v₀ η) hb hμ hγ₀ (hm.mono (image_mono hsub))
    (fun t ht => hcμ t (hsub ht)) (hS'.mono hsub)
    (fun t ht => (hSd t (hsub ht)).mono hsub) ho
    (zero_lt_one.trans_le hω) (ratio_bound hω hG hγ₁) hκ hsmall hdamp
  simpa only [sub_zero] using h

/-- Equation `eq:decay` once the global variation bound has been obtained.
The hypotheses on the spectrum and the positive damping floor in the
paper are used by the prior argument giving the variation bound. -/
theorem decay_ae_of_bounded_variation
    (hsol : Local.IsSolution ν ω γ m (Ici 0) 0 u₀ v₀ u v)
    (hμ : 0 < μ) (hG : 0 ≤ G) (hγ : ∀ᵐ η ∂ν, 0 ≤ γ η ∧ γ η ≤ G * (1 + ω η))
    (hω : ∀ᵐ η ∂ν, 1 ≤ ω η)
    (hS : EqOn S (fun t => Local.strain ν ω (u t)) (Ici 0))
    (hm : LipschitzOnWith K m (S '' Ici 0)) (hcμ : ∀ t ∈ Ici 0, μ ≤ m (S t))
    (hS' : ContinuousOn S' (Ici 0))
    (hSd : ∀ t ∈ Ici 0, HasDerivWithinAt S (S' t) (Ici 0) t)
    (hM : ∀ t ≥ 0, variation K 0 S' t ≤ M) :
    ∃ C > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∀ᵐ η ∂ν, ∀ t ≥ (0 : ℝ),
      ‖ω η • u t η‖ ^ 2 + ‖v t η‖ ^ 2 ≤
        C * Real.exp (-κ₁ * γ η * t) * (‖ω η • u₀ η‖ ^ 2 + ‖v₀ η‖ ^ 2) := by
  obtain ⟨k, hk, _, hsmall, hdamp⟩ := exists_kappa hμ (by positivity : 0 ≤ 2 * G)
  have hc₀ := hμ.le.trans (hcμ 0 (mem_Ici.mpr le_rfl))
  have h := one_frequency_ae hsol hμ hG hγ hS hm hcμ hS' hSd hk.le hsmall hdamp
  refine ⟨_, prefactor_pos hμ hc₀ M, 2 * k / 3, by positivity, (h.and hω).mono ?_⟩
  rintro η ⟨he, hωη⟩ t ht
  simpa only [neg_mul] using decay_of_one_frequency hμ (hcμ t ht) hc₀ (hM t ht)
    (he hωη t ht Icc_subset_Ici_self)

end Damping.Modal
