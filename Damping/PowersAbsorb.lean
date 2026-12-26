module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Absorbing polynomial factors in a Gevrey weight

The bound holds down to frequency zero, so a spectral gap is unnecessary.
-/

noncomputable section

namespace Damping.Powers

open Filter Real

/-- Uniform absorption at any positive radius, including zero frequency. -/
theorem absorb_rpow {p a r : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ^ p ≤ C * Real.exp (r * x ^ a) := by
  have ho := ((isLittleO_log_rpow_atTop ha).const_mul_left p).bound hr
  obtain ⟨b, hb⟩ := eventually_atTop.1 ho
  have hc := Real.one_le_rpow (le_max_left 1 b) hp
  refine ⟨(max 1 b)^p, zero_lt_one.trans_le hc, fun x hx => ?_⟩
  rcases le_total x (max 1 b) with hxb | hbx
  · exact (Real.rpow_le_rpow hx hxb hp).trans
      (le_mul_of_one_le_right (zero_le_one.trans hc) (Real.one_le_exp (by positivity)))
  · have hx1 := (le_max_left 1 b).trans hbx
    have hx0 := zero_lt_one.trans_le hx1
    have h := hb x ((le_max_right 1 b).trans hbx)
    rw [Real.norm_of_nonneg (mul_nonneg hp (log_nonneg hx1)),
      Real.norm_of_nonneg (Real.rpow_nonneg hx _)] at h
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hc)
    rw [← Real.exp_log (Real.rpow_pos_of_pos hx0 p), Real.log_rpow hx0]
    exact Real.exp_le_exp.mpr h

end Damping.Powers
