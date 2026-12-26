module

public import Unified.TrialBudget
public import Unified.InverseShot
public import Unified.BootstrapScale

@[expose] public section

/-!
# A common large scale for both active inputs

The previous active error and the radius of every trial are small
relative to the neighborhood for the uniform mixed estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Filter Weights.Inverse

variable {a R μ L ρ C D A V H B J ν : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

structure Early (a R μ ρ D H J : ℝ) (U H₀ : ℕ → ℝ) : Prop where
  positive : 0 < μ
  prior : total a R U H₀ * D ≤ reserve ρ H J / 4
  step : 2 * total a R U H₀ * J ≤ reserve ρ H J / 2

theorem TrialBudget.early (hb : TrialBudget a μ L ρ C D A V H B J ν)
    (hρ : 0 < ρ) (h : Family a 𝒰 𝒮 ℋ) (hμ : 0 < μ) :
    ∀ᶠ R : ℝ in atTop, Early a R μ ρ D H J (𝒰 R) (ℋ R) := by
  have ht := h.total_tendsto.mul_const D
  have hs := (h.total_tendsto.const_mul 2).mul_const J
  rw [zero_mul] at ht
  rw [mul_zero,zero_mul] at hs
  have hpos := reserve_pos hρ hb.one hb.positive
  filter_upwards [ht.eventually_le_const (show 0 < reserve ρ H J / 4 by positivity),
    hs.eventually_le_const (half_pos hpos)] with R hu hv
  exact ⟨hμ,hu,hv⟩

end Kirchhoff.Unified.Stage
