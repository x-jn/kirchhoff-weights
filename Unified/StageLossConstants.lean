module

public import Unified.StageLossDistance
public import Unified.StageLossOverlap
public import Unified.StageEnergyBox
public import Unified.StageLoss

@[expose] public section

/-!
# Order of choices for the energy coordinate

The primary radius uses only fixed compact bounds and the coefficient
of the decaying error. All constants depending on the final active
radius occur in the secondary gain. In particular that gain may be
chosen after the radius in the energy coordinate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Waits Real Filter

/-- U controls the two velocity profiles, T the two lengths and A
the leading coefficient in the reference comparison. -/
structure Compact where
  U : ℝ
  T : ℝ
  A : ℝ
  hU : 0 ≤ U
  hT : 0 ≤ T
  hA : 0 ≤ A

/-- J controls the chart difference, L the frequency and old loss
constants, D the weight coefficient in the reference comparison. -/
structure Input where
  J : ℝ
  L : ℝ
  D : ℝ
  hJ : 0 ≤ J
  hL : 0 ≤ L
  hD : 0 ≤ D

namespace Compact

variable (g : Compact) (q : Input)

def multiplier := gain (6*g.U) g.T * variation g.U g.T
def leading := g.multiplier * g.A
def recent := 8*g.U^2*g.T
def radius (a μ : ℝ) := energyCap a g.leading μ
def secondary (a μ : ℝ) :=
  max (q.L * (q.J + g.radius a μ + 1)) (g.multiplier * q.D)

theorem multiplier_nonneg : 0 ≤ g.multiplier := mul_nonneg
  (gain_nonneg (mul_nonneg (by norm_num) g.hU) g.hT)
  (zero_le_one.trans (variation_one g.hU g.hT))

theorem leading_nonneg : 0 ≤ g.leading := mul_nonneg g.multiplier_nonneg g.hA
theorem recent_nonneg : 0 ≤ g.recent :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) g.hT

variable {a α μ : ℝ} {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem radius_pos (ha : 0 < a) (hμ : 0 < μ) : 0 < g.radius a μ := by
  have ht : 0 < 1 - exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ))
  have hA := g.leading_nonneg
  unfold radius energyCap Damping.Extension.energyRadius
  positivity

theorem secondary_nonneg (a μ : ℝ) : 0 ≤ g.secondary q a μ :=
  (mul_nonneg g.multiplier_nonneg q.hD).trans (le_max_right ..)

theorem threshold (h : Family a 𝒱 𝒮 ℋ) (hα : 0 < α) (K W : ℕ) (μ : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      EnergyReady a R α (𝒱 R) (𝒮 R) (ℋ R) K W (g.secondary q a μ) g.recent ∧
      Moments a R α q.L (𝒮 R) :=
  (h.energy_ready hα K W (g.secondary_nonneg q a μ) g.recent_nonneg).and
    (moments_ready h hα q.hL)

end Compact
end Kirchhoff.Unified.Stage.Loss
