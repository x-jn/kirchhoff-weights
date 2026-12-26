module

public import Unified.InverseShot
public import Unified.BootstrapScope
public import Unified.BootstrapScale

@[expose] public section

/-!
# Uniform scales for the enlarged trial

The cost of changing passive data and energy is set by the shift
bound. The cost of a step on the fresh edge uses only the drift
of the forecast. All smallness requirements hold on the same tail
of the family of schedules.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Filter

variable {a R α μ β η κ ρ C J A H L V : ℝ}
    {K W : ℕ} {U S₀ H₀ : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

structure ActiveScale (a R α μ β η C J A L V κ ρ H : ℝ) (K W : ℕ)
    (U S₀ H₀ : ℕ → ℝ) : Prop where
  trial : Bootstrap.TrialScale a R α μ β η C J A L V κ K W U S₀ H₀
  tail : Bootstrap.Scale a R α μ L 1 C U S₀ H₀
  prior : total a R U H₀ * C ≤ reserve ρ H J / 4
  step : 2 * total a R U H₀ * J ≤ reserve ρ H J / 2
  near : η ≤ scalarReserve ρ H L J
  pos : 0 < J
  radius : 0 < ρ
  bound : 1 ≤ H
  lip : L ≤ H-1


theorem Family.active_scales (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hμ : α < μ) (hβ : 0 ≤ β)
    (hη : 0 < η) (hc : η ≤ scalarReserve ρ H L J)
    (hC : 0 ≤ C) (hJ : 0 < J) (hA : 0 ≤ A) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hH : 1 ≤ H) (hLH : L ≤ H-1) (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop,
      ActiveScale a R α μ β η C J A L V κ ρ H K W (𝒰 R) (𝒮 R) (ℋ R) := by
  have h₀ : η ≤ 1 := hc.trans ((scalarReserve_le hρ hH hL hJ).1.trans
    (min_le_of_left_le (min_le_right ..)))
  have ht := h.total_tendsto.mul_const C
  have hs := (h.total_tendsto.const_mul 2).mul_const J
  rw [zero_mul] at ht
  rw [mul_zero,zero_mul] at hs
  have hpos := reserve_pos hρ hH hJ

  filter_upwards [Bootstrap.trial_scales h hα hμ hβ hη h₀ hC hJ.le hA hL hV hκ K W,
    Bootstrap.scales h hα hμ hL zero_le_one C,ht.eventually_le_const
      (show 0 < reserve ρ H J / 4 by positivity),
    hs.eventually_le_const (half_pos hpos)] with R hu hv h₁ h₂
  exact ⟨hu,hv,h₁,h₂,hc,hJ,hρ,hH,hLH⟩

end Kirchhoff.Unified.Stage
