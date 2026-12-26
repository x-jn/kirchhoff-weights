module

public import Kirchhoff.Gevrey.Shift
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Bounds for shifted power weights

A shifted real power controls the total physical duration. A second
explicit bound compares the weighted geometric progression with its
square root. Both constants are independent of the truncation.

The comparison extends the fourth-power estimate for integer clocks.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real

variable {a : ℝ} {L : Shift}

def total (L : Shift) := 1 + |∑' j, profile L j|

theorem total_pos (L : Shift) : 0 < total L := by unfold total; positivity

theorem profile_summable (hL : 0 < L.x) : Summable (profile L) := by
  have hs := (Real.summable_one_div_nat_add_rpow L.x L.p).mpr L.hp
  refine (hs.mul_left (L.x ^ L.p)).congr fun j => ?_
  rw [abs_of_pos (by positivity), add_comm (j:ℝ), profile,
    Real.div_rpow hL.le (by positivity), ← mul_div_assoc, mul_one]

theorem profile_sum (hL : 0 < L.x) (s : Finset ℕ) :
    ∑ j ∈ s, profile L j ≤ total L := by
  apply ((profile_summable hL).sum_le_tsum s (fun j _ => (profile_pos hL j).le)).trans
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

def root (a : ℝ) (L : Shift) := (√a) ^ L.p⁻¹

private theorem root_gt (ha : 1 < a) (L : Shift) : 1 < root a L :=
  Real.one_lt_rpow (by simpa using Real.sqrt_lt_sqrt zero_le_one ha) (inv_pos.mpr L.pos)

def profileFactor (a : ℝ) (L : Shift) : ℝ :=
  (1 + 1 / (L.x * (root a L - 1))) ^ L.p

theorem profileFactor_ge (ha : 1 < a) (hL : 0 < L.x) : 1 ≤ profileFactor a L := by
  have hu := sub_pos.mpr (root_gt ha L)
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) L.pos.le

theorem profile_dominated (ha : 1 < a) (hL : 0 < L.x) (j : ℕ) :
    1 ≤ profileFactor a L * (√(a^j) * profile L j) := by
  have ha₀ := zero_lt_one.trans ha
  have hr := root_gt ha L
  have hu := sub_pos.mpr hr
  have h₁ := one_add_mul_sub_le_pow (show -1 ≤ root a L by linarith) j
  have h₂ : 1 ≤ root a L ^ j := one_le_pow₀ hr.le
  have h₃ : (L.x + j) / L.x ≤ (1 + 1 / (L.x * (root a L - 1))) * root a L ^ j := by
    rw [add_div, div_self hL.ne', add_mul, one_mul]
    apply add_le_add h₂
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity : 0 < L.x * (root a L - 1))).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
    linarith only [h₁]
  have h₄ := Real.rpow_le_rpow (by positivity) h₃ L.pos.le
  have he : (root a L ^ j) ^ L.p = √(a^j) := by
    rw [← Real.rpow_pow_comm (zero_lt_one.trans hr).le, root,
      Real.rpow_inv_rpow (Real.sqrt_nonneg _) L.pos.ne', Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, Real.rpow_pow_comm ha₀.le]
  rw [Real.mul_rpow (by positivity) (by positivity), he] at h₄
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₄ (profile_pos hL j).le)
  rw [profile, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ hL.ne', div_self (by positivity), Real.one_rpow]

theorem profile_lower (ha : 1 < a) (hL : 0 < L.x) (j : ℕ) :
    √(a^j) ≤ profileFactor a L * (a^j * profile L j) := by
  have ha₀ := zero_lt_one.trans ha
  calc
    _ ≤ √(a^j) * (profileFactor a L * (√(a^j) * profile L j)) :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (profile_dominated ha hL j)
    _ = _ := by
      rw [show √(a^j) * (profileFactor a L * (√(a^j) * profile L j)) =
        profileFactor a L * ((√(a^j)) ^ 2 * profile L j) by ring, Real.sq_sqrt (by positivity)]

#print axioms profile_summable
#print axioms profile_sum
#print axioms profile_dominated
#print axioms profile_lower

end Kirchhoff.Gevrey.FarSum
