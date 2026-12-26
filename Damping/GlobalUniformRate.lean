module

public import Damping.GlobalVariation

@[expose] public section

/-!
# A decay rate depending only on the two structural bounds

After finding a finite variation bound, we apply the one-frequency
estimate with a fresh choice of the cross coefficient. This choice
is made solely from the positive Kirchhoff floor μ and the linear
growth constant G. The Lipschitz constant and the total variation
enter only the prefactor.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace Damping

namespace Modal

def crossCoefficient (μ G : ℝ) : ℝ :=
  min 1 (min (Real.sqrt μ / 2 / (2*G + 1)) (4 / (3 + 4 * (2*G)^2 / μ)))

/-- An explicit value of κ₁ in the uniform estimate. -/
def decayRate (μ G : ℝ) : ℝ := 2 * crossCoefficient μ G / 3

variable {μ G : ℝ}

private theorem coefficient_bounds (hμ : 0 < μ) (hG : 0 ≤ G) :
    0 < crossCoefficient μ G ∧ crossCoefficient μ G ≤ 1 ∧
      crossCoefficient μ G * (2*G) ≤ Real.sqrt μ / 2 ∧
      crossCoefficient μ G * (3 + 4 * (2*G)^2 / μ) ≤ 4 := by
  have hpos : 0 < crossCoefficient μ G := by unfold crossCoefficient; positivity
  refine ⟨hpos,min_le_left _ _,?_,?_⟩
  · refine le_trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hpos.le) ?_
    exact (le_div_iff₀ (by positivity : 0 < 2*G + 1)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀ (by positivity : 0 < 3 + 4 * (2*G)^2 / μ)).mp
      ((min_le_right _ _).trans (min_le_right _ _))

theorem decayRate_pos (hμ : 0 < μ) (hG : 0 ≤ G) : 0 < decayRate μ G := by
  have := (coefficient_bounds hμ hG).1
  unfold decayRate
  positivity

end Modal

/-- The controls involve a single scalar strain function. The same
controls can therefore be used in every spectral realization. -/
structure VariationControl (μ : ℝ) (m S S' : ℝ → ℝ) (K : ℝ≥0) (M : ℝ) : Prop where
  lip : LipschitzOnWith K m (S '' Ici 0)
  floor : ∀ t ∈ Ici 0, μ ≤ m (S t)
  continuous : ContinuousOn S' (Ici 0)
  derivative : ∀ t ∈ Ici 0, HasDerivWithinAt S (S' t) (Ici 0) t
  bounded : ∀ t ∈ Ici 0, Modal.variation K 0 S' t ≤ M

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω g : Y → ℝ}
    {μ G M : ℝ} {K : ℝ≥0} {m S S' γ δ φ : ℝ → ℝ}
    {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- The a priori bound extracted from the Osgood argument. The rate
used internally for the split is no longer needed. -/
theorem variationControl_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hμm : ∀ x ≥ 0, μ ≤ m x)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v)
    (hgap : ∃ η > (0 : ℝ), ∀ᵐ y ∂ν, 1 ≤ ω y ∧ η ≤ γ (ω y)) :
    ∃ (K : ℝ≥0) (M : ℝ), VariationControl μ m
      (fun t => Local.strain ν ω (u t)) (fun t => Local.strainRate ν ω (u t) (v t)) K M := by
  obtain ⟨K,_,M,hb,hM⟩ := estimates_of_profiles hprofiles hm hμ hμm hmω hω hD hdata
    hs ordConnected_Ici Subset.rfl zero_lt_one (mem_Ici.mpr zero_le_one) (Or.inr hgap)
  exact ⟨K,M,hb.lip,fun t _ => hμm _ (Energy.strain_nonneg ν ω (u t)),
    hs.continuousOn_strainRate hω hmω,
    fun _ ht => hs.hasDerivWithinAt_strain ordConnected_Ici hω hmω ht,hM⟩

/-- The estimate with both constants fixed. Frequencies below one are
allowed if the initial data vanish on that part of the model. -/
theorem VariationControl.decay (h : VariationControl μ m S S' K M)
    (hμ : 0 < μ) (hG : 0 ≤ G) (hg : ∀ᵐ y ∂ν, 0 ≤ g y ∧ g y ≤ G * (1 + ω y))
    (hs : Local.IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v)
    (hS : EqOn S (fun t => Local.strain ν ω (u t)) (Ici 0))
    (hz : ∀ᵐ y ∂ν, ω y < 1 → u₀ y = 0 ∧ v₀ y = 0) :
    ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
      ‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
        Modal.prefactor μ (m (S 0)) M * Real.exp (-Modal.decayRate μ G * g y * t) *
          (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2) := by
  obtain ⟨hκ,_,hsmall,hdamp⟩ := Modal.coefficient_bounds hμ hG
  have hhi := Modal.one_frequency_ae hs hμ hG hg hS h.lip h.floor h.continuous
    h.derivative hκ.le hsmall hdamp
  have hlo := Modal.energy_ae hs hμ (hg.mono fun _ hy => hy.1) hS h.lip h.floor
    h.continuous h.derivative
  have hc₀ := hμ.le.trans (h.floor 0 (mem_Ici.mpr le_rfl))
  filter_upwards [hhi,hlo,hz] with y hh hl hy t ht
  rcases le_or_gt 1 (ω y) with hω|hω
  · simpa only [Modal.decayRate,neg_mul] using
      Modal.decay_of_one_frequency hμ (h.floor t ht) hc₀ (h.bounded t ht)
        (hh hω t ht Icc_subset_Ici_self)
  obtain ⟨hu,hv⟩ := hy hω
  have he : Modal.energy (m (S t)) (ω y • u t y) (v t y) ≤ 0 := by
    simpa [Modal.energy,hu,hv] using hl t ht Icc_subset_Ici_self
  refine (Modal.norm_sq_le_energy hμ (h.floor t ht) _ _).trans ?_
  rw [hu,hv,smul_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) he

end Damping
