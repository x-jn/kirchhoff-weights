module

public import Damping.TransferPast

@[expose] public section

/-!
# Absorbing derivative jumps in the fast cost

The two derivatives at a join are measured in different time units.
Each endpoint is charged to its own inverse relative frequency. The
reserve in the rate at 2M suffices for both endpoints of every arc.
-/

noncomputable section
namespace Damping.Transfer.Arc

variable {M : ℝ}

theorem threshold_eq (hm : 0 < M) : threshold M = M^4/2 := by
  unfold threshold
  field_simp

theorem price_eq (hm : 0 < M) : price M = M^2 + (1+3*M^3)*M^3/2 := by
  unfold price jumpCost
  field_simp

theorem rate_eq (hm : 0 < M) : rate M = M^5/2 + 3*M^8/4 := by
  rw [rate,threshold_eq hm]
  field_simp

theorem threshold_twice (hm : 0 < M) : threshold M ≤ threshold (2*M) := by
  rw [threshold_eq hm,threshold_eq (by positivity : 0 < 2*M)]
  gcongr
  linarith

theorem price_twice (hm : 0 < M) : price M ≤ price (2*M) := by
  rw [price_eq hm,price_eq (by positivity : 0 < 2*M)]
  have h : M ≤ 2*M := by linarith
  gcongr

theorem rate_reserve (hm : 1 ≤ M) :
    rate M + 2*M*price M ≤ rate (2*M) := by
  have h := zero_lt_one.trans_le hm
  rw [rate_eq h,price_eq h,rate_eq (by positivity : 0 < 2*M)]
  linarith only [pow_le_pow_right₀ hm (by decide : 3 ≤ 5),
    pow_le_pow_right₀ hm (by decide : 4 ≤ 5), pow_le_pow_right₀ hm (by decide : 7 ≤ 8),
    pow_nonneg h.le 5,pow_nonneg h.le 8]

end Damping.Transfer.Arc
