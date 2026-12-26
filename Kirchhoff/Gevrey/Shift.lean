module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real logarithmic exponents for the waiting schedule

The shift is chosen after the exponent and the geometric frequency ratio.
The initial scale and the truncation are chosen later.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Real

structure Shift where
  x : ℝ
  p : ℝ
  hp : 1 < p

theorem Shift.pos (L : Shift) : 0 < L.p := zero_lt_one.trans L.hp

namespace FarSum

def profile (L : Shift) (j : ℕ) := (L.x / (L.x + j)) ^ L.p

variable {L : Shift}

theorem profile_zero (hL : 0 < L.x) : profile L 0 = 1 := by
  simp [profile, hL.ne']

theorem profile_one (L : Shift) : profile L 1 = (L.x / (L.x + 1)) ^ L.p := by
  simp [profile]

theorem profile_pos (hL : 0 < L.x) (j : ℕ) : 0 < profile L j := by
  unfold profile
  positivity

theorem profile_mono (hL : 0 < L.x) : Antitone (profile L) := by
  intro i j h
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hL.le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr h) _)) L.pos.le

theorem profile_mul (hL : 0 < L.x) (j k : ℕ) :
    profile L j * profile L k ≤ profile L (j+k) := by
  rw [profile, profile, profile, ← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add]
  apply Real.rpow_le_rpow (by positivity) _ L.pos.le
  field_simp
  nlinarith only [Nat.cast_nonneg (α := ℝ) (j*k), Nat.cast_mul (α := ℝ) j k]

end FarSum

end Kirchhoff.Gevrey
