module

public import Kirchhoff.Cascade.Growth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace Kirchhoff.Cascade

/-- Choose the clock after fixing the real frequency ratio. -/
@[instance_reducible] def Growth.ofBounds {a : ℝ} (ha : 1 < a) (hb : a < 18/5) : Growth where
  rate := Real.log a / 3
  pos := div_pos (Real.log_pos ha) (by norm_num)
  step := by
    apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 2))
    have h := Real.log_le_log (zero_lt_one.trans ha)
      (hb.le.trans (show (18:ℝ)/5 ≤ (2:ℝ)^3 by norm_num))
    rw [Real.log_pow] at h
    norm_num at h
    linarith

end Kirchhoff.Cascade
