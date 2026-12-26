module

public import Damping.Statement
public import Damping.WaitsCriterion
public import Weights.WaitCriterion
public import Weights.Global

@[expose] public section

/-!
# A single integral for spectral weights and damping

The monotone product is sampled on the same geometric grid in the two
constructions. Its Lebesgue integral has no atom at 1. This observation
does not change the endpoint of the spectral data condition.
-/

noncomputable section
open Set Filter MeasureTheory
open Kirchhoff.Weights

namespace Kirchhoff.Threshold

variable {γ φ : ℝ → ℝ}

/-- The numerator of the unified integral on the high spectrum. -/
def profile (γ φ : ℝ → ℝ) (x : ℝ) : ℝ := (1 + γ x) * (φ x + γ x)

abbrev integral (γ φ : ℝ → ℝ) : ENNReal := Damping.Waits.criterion γ φ

theorem weight_iff : Damping.Weight φ ↔ IsWeight φ :=
  ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

theorem profile_isWeight (hg : Damping.RegularDamping γ) (hp : IsWeight φ) :
    IsWeight (profile γ φ) := by
  have h (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) := hg.2.1 x (zero_le_one.trans hx)
  constructor
  · exact fun x hx => mul_nonneg (add_nonneg zero_le_one (h x hx))
      (add_nonneg (hp.1 x hx) (h x hx))
  intro x hx y hy hxy
  have hxy' := (hg.1.mono (Ici_subset_Ici.mpr zero_le_one)) hx hy hxy
  exact mul_le_mul (add_le_add le_rfl hxy') (add_le_add (hp.2 hx hy hxy) hxy')
    (add_nonneg (hp.1 x hx) (h x hx)) (add_nonneg zero_le_one (h y hy))

theorem converges_iff_profile :
    Damping.Converges γ φ ↔ FiniteWeight (profile γ φ) := by
  unfold Damping.Converges FiniteWeight profile
  exact (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume) (b := (1 : ℝ))
    (by finiteness)).symm

theorem finite_iff (hg : Damping.RegularDamping γ) (hp : IsWeight φ) :
    integral γ φ < ⊤ ↔ FiniteWeight (profile γ φ) :=
  (Damping.Waits.finite_iff hg.1 hg.2.1 hp.2 hp.1).symm.trans converges_iff_profile

theorem sampling_iff (hg : Damping.RegularDamping γ) (hp : IsWeight φ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 1 < a) :
    integral γ φ < ⊤ ↔
      Summable (fun j : ℕ => (1 + γ (R*a^j)) * (φ (R*a^j) + γ (R*a^j)) / (R*a^j)) :=
  (finite_iff hg hp).trans (finiteWeight_iff_sampling (profile_isWeight hg hp) hR ha)

theorem zero_regular : Damping.RegularDamping (fun _ => 0) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, 0, zero_lt_one, ?_⟩
  intro x hx y hy h
  simp

@[simp] theorem profile_zero : profile (fun _ => 0) φ = φ := by
  funext x
  simp [profile]

theorem zero_formula :
    integral (fun _ => 0) φ =
      ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2) := by
  simp [integral, Damping.Waits.criterion]

theorem zero_finite_iff (hp : IsWeight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤ ↔ FiniteWeight φ := by
  rw [← zero_formula, finite_iff zero_regular hp, profile_zero]

theorem zero_top_iff (hp : IsWeight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) = ⊤ ↔ ¬ FiniteWeight φ := by
  rw [← zero_finite_iff hp, lt_top_iff_ne_top, not_not]

theorem zero_global {f g : ℝ → ℝ} (hp : IsWeight φ)
    (h : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) = ⊤)
    (hd : ∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) : GlobalString f g :=
  global_of_divergent hp ((zero_top_iff hp).mp h) hd

end Kirchhoff.Threshold
