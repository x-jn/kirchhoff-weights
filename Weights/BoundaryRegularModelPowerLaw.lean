module

public import Damping.LogWeightsDomains
public import Damping.PowersCriteria
public import Damping.Statement

@[expose] public section

/-!
# Power damping and the single logarithmic weight for domain examples

At zero damping the exponent σ has no effect on the equation. Its
effective value is set to zero before choosing the weight and data.
-/

noncomputable section
namespace Kirchhoff.Weights

open Damping

variable {δ σ : ℝ}

def effectiveExponent (δ σ : ℝ) : ℝ := if δ = 0 then 0 else σ

@[simp] theorem effectiveExponent_zero (σ : ℝ) : effectiveExponent 0 σ = 0 := by
  simp [effectiveExponent]

theorem effectiveExponent_of_pos (hδ : 0 < δ) (σ : ℝ) : effectiveExponent δ σ = σ := by
  simp [effectiveExponent,hδ.ne']

theorem effectiveExponent_nonneg (δ : ℝ) (hσ : 0 ≤ σ) : 0 ≤ effectiveExponent δ σ := by
  unfold effectiveExponent
  split
  · exact le_rfl
  · exact hσ

theorem effectiveExponent_lt (δ : ℝ) (hσ : σ < 1/4) : effectiveExponent δ σ < 1/4 := by
  unfold effectiveExponent
  split
  · norm_num
  · exact hσ

theorem power_effectiveExponent (δ σ : ℝ) :
    Powers.power δ σ = Powers.power δ (effectiveExponent δ σ) := by
  by_cases hd : δ = 0
  · subst δ
    ext
    simp [Powers.power]
  · simp [effectiveExponent,hd]

/-- Both the regularity and the convergence assumptions of the operator
theorem, for a single weight fixed before the Gevrey order and radius. -/
theorem power_log_parameters (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    RegularDamping (Powers.power δ σ) ∧
    Weight (LogWeights.weight (effectiveExponent δ σ)) ∧
    Converges (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) := by
  have hl := effectiveExponent_lt δ hlt
  refine ⟨⟨Powers.power_mono hδ hσ,fun _ hx => Powers.power_nonneg hδ σ hx,
    2 * σ,by linarith,Powers.power_quotient_mono hδ hσ le_rfl⟩,
    ⟨LogWeights.weight_mono hl.le,fun _ hx => LogWeights.weight_nonneg hx⟩,?_⟩
  rw [power_effectiveExponent δ σ]
  exact LogWeights.common_finite_including_zero hδ (effectiveExponent_nonneg δ hσ) hl

end Kirchhoff.Weights
