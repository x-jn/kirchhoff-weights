module

public import Kirchhoff.Cascade.Gaussian
public import Kirchhoff.Cascade.Residual
public import Kirchhoff.Cascade.Trial

@[expose] public section

set_option linter.concreteInstances false

/-!
# A common initial index for the active matching problem

All estimates below hold before selecting the finite truncation, with the
same bound for every passive label.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Filter

variable {κ α μ : ℝ}

theorem eventually_threshold [Kirchhoff.Cascade.Growth] (hκ : 0 < κ) (hα : 0 < α) (hμ : α < μ)
    (n : ℕ) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop, 3 ≤ J ∧ n ≤ J ∧ 2*κ ≤ (μ-α)*J ∧
      2*M*δ κ J 0 ≤ ρ ∧ ∀ l, 2 * R α J l ≤ 1 := by
  have hJ := (Tendsto.const_mul_atTop (sub_pos.mpr hμ)
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * κ))
  have hR := (Gaussian.weighted_R_tendsto hα (show (0 : ℝ) < 1 by norm_num)).eventually_le_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop n, hJ,
    Residual.uniform_small hκ (2*M) hρ, hR] with J hj hn hμJ he hs
  refine ⟨hj, hn, hμJ, he, fun l => ?_⟩
  have ht : R α J l ≤ 1 / 2 := by
    have hs' : Summable (R α J) := by
      simpa using Gaussian.summable_weighted_R hα (show (0 : ℝ) < 1 by norm_num) J
    refine (hs'.le_tsum l (fun _ _ => (Gaussian.radius_pos ..).le)).trans ?_
    simpa using hs
  linarith only [ht]

end Kirchhoff.Cascade.Trial.Active
