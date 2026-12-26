module

public import Unified.TrialBudget
public import Unified.BootstrapScale

@[expose] public section

/-!
# The scalar reserve covers the common middle

The active Lipschitz constant is the one in the inverse problem. It
need not agree with the Lipschitz constant used for the moving pair.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse

variable {a μ L ρ C D A V H B J ν : ℝ}

theorem scalarReserve_allowance (hL : 0 ≤ L) :
    scalarReserve ρ H L J ≤ Bootstrap.allowance L 1 := by
  have hr : reserve ρ H J ≤ 1 :=
    (min_le_left ..).trans (min_le_right ..)
  unfold scalarReserve Bootstrap.allowance
  calc
    _ ≤ 1 / (4 * (L + 1)) := div_le_div_of_nonneg_right hr (by positivity)
    _ ≤ 1 / (1 + (2 + 1) * L) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)

theorem TrialBudget.allowance (h : TrialBudget a μ L ρ C D A V H B J ν) (hL : 0 ≤ L) :
    ν ≤ Bootstrap.allowance L 1 :=
  h.room.trans (scalarReserve_allowance hL)

theorem TrialBudget.radius (h : TrialBudget a μ L ρ C D A V H B J ν) (hL : 0 ≤ L) :
    ν ≤ ρ := by
  have hr : reserve ρ H J ≤ ρ :=
    (min_le_left ..).trans (min_le_left ..)
  have hb := (le_div_iff₀ (show 0 < 4 * (L+1) by positivity)).mp h.room
  exact (show ν ≤ ν * (4 * (L+1)) by
    linarith only [h.inside,mul_nonneg h.inside.le hL]).trans (hb.trans hr)

end Kirchhoff.Unified.Stage
