module

public import Unified.StageBands
public import Unified.StagePassiveArc

@[expose] public section

/-!
# The tilt on every measured label

The transfer budget bounds both the dimensionless shear and its
quotient by the square root of the base stiffness. Thus the common
comparison windows are valid also for very small positive stiffness.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive.PreparedTrial

open Cascade Cascade.Directions Damping.Waits Real
open Damping.Transfer.Modal (Trace)

variable {q : Constants} {a R α μ L : ℝ} {V S H : ℕ → ℝ} {e : ℕ → ℕ} {K W N : ℕ}
  {F : Trace Label} {A : Label → ℕ → Op} {z : HalfStay.Route} {i : Label}
  (u : PreparedTrial q a R α μ V S H e K W N F A z)
include u

theorem test_label (hi : introEdge i < N) (hβ : 0 ≤ F.base) (hL : u.B ≤ L) :
    Test a R F.base (F.friction (F.frequency i)) (F.frequency i) L i.1 := by
  have h := u.bounds i hi
  have hw := u.uniform.damping.toReady.toSchedule
  refine ⟨h.pos hw, h.upper.trans (mul_le_mul_of_nonneg_right hL
    (freq_pos hw.rpos hw.apos i.1).le),
    Damping.Transfer.small_shear u.constants.large (h.shear hw u.budget),?_⟩

  have hs := Damping.Transfer.shear_ratio_small (γ := F.friction) hw (le_refl 1)
    (zero_le_one.trans h.box) (h.pos hw) h.inverse h.sign h.ceiling u.budget.shear
  rw [Real.sqrt_one, one_mul] at hs
  have hu : 2 * (F.friction (F.frequency i) / F.frequency i) ^ 2 ≤ 1 := by
    have hh := hs.trans (inv_anti₀ (by norm_num : (0:ℝ) < 2)
      (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) u.constants.large))
    linarith only [hh]
  rw [mul_div_assoc,mul_pow,Real.sq_sqrt hβ,mul_left_comm]
  exact mul_le_of_le_one_right hβ hu

end Kirchhoff.Unified.Stage.Passive.PreparedTrial
