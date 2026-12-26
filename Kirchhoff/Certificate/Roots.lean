module

public import Kirchhoff.Certificate.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Square roots, reciprocals and exact input scaling

The square root of a positive endpoint in ticks uses one extra factor
of the scale under the radical. The reciprocal uses the square of the
scale and reverses the endpoint order. Both upper endpoints include
one additional tick, even for an exact integer result. A reciprocal
is used only for a ball strictly separated from zero.

Input coordinates and times have denominator `2^170`. The decimal
frame entries instead use truncation toward zero and one tick of slack.
-/

namespace Kirchhoff.Certificate.B

/-- Convert a point on the input grid exactly. -/
def coord (t : ℤ) : B := ⟨t * 2 ^ 26, 0⟩

/-- One tick covers the signed truncation error of a rational. -/
def ofRatio (num den : ℤ) : B := ⟨(num * unit).tdiv den, 1⟩

/-- A frame entry on the decimal grid of step `10⁻¹⁴`. -/
def frame (z : ℤ) : B := ofRatio z 100000000000000

/-- Integer square root for nonnegative inputs. -/
def rootFloor (z : ℤ) : ℤ := z.toNat.sqrt

def root (a : B) : B :=
  limits (rootFloor (unit * a.lo)) (rootFloor (unit * a.hi) + 1)

def recipPos (a : B) : B :=
  limits (unit * unit / a.hi) (unit * unit / a.lo + 1)

def recip (a : B) : B :=
  if a.hi < 0 then -(-a).recipPos else a.recipPos

theorem mem_coord (t : ℤ) : (coord t).Mem ((t : ℝ) / 2 ^ 170) := by
  simp only [Mem, Encloses, coord, unit, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_zero]
  have h : (t : ℝ) / 2 ^ 170 * 2 ^ 196 = t * 2 ^ 26 := by ring
  rw [h, sub_self, abs_zero]

theorem mem_ofRatio (num : ℤ) {den : ℤ} (hd : 0 < den) :
    (ofRatio num den).Mem ((num : ℝ) / den) := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  simp only [Mem, Encloses, ofRatio, Int.cast_one, div_mul_eq_mul_div]
  rw [div_sub' hd'.ne', abs_div, abs_of_pos hd', div_le_one hd']
  simpa only [Int.cast_mul] using tdiv_error (num * unit) hd

theorem mem_frame (z : ℤ) : (frame z).Mem ((z : ℝ) / 100000000000000) := by
  simpa only [frame, Int.cast_ofNat] using
    mem_ofRatio z (den := 100000000000000) (by decide)

private theorem rootFloor_bounds {z : ℤ} (hz : 0 ≤ z) :
    (rootFloor z : ℝ) ^ 2 ≤ z ∧ (z : ℝ) ≤ ((rootFloor z + 1 : ℤ) : ℝ) ^ 2 := by
  have hl : (rootFloor z) ^ 2 ≤ z := calc
    _ ≤ (z.toNat : ℤ) := by unfold rootFloor; exact_mod_cast Nat.sqrt_le' z.toNat
    _ = z := Int.toNat_of_nonneg hz
  have hh : z ≤ (rootFloor z + 1) ^ 2 := calc
    z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
    _ ≤ (rootFloor z + 1) ^ 2 := by
      unfold rootFloor
      exact_mod_cast (Nat.lt_succ_sqrt' z.toNat).le
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

variable {a : B} {x : ℝ}

theorem Mem.root (hx : a.Mem x) (ha : 0 < a.lo) : a.root.Mem (Real.sqrt x) := by
  have hlu : 0 < unit * a.lo := mul_pos unit_pos ha
  have hhu : 0 < unit * a.hi := mul_pos unit_pos (ha.trans_le hx.lo_le_hi)
  have hxu : 0 < x * (unit : ℝ) := lt_of_lt_of_le (by exact_mod_cast ha) hx.bounds.1
  have hx' := pos_of_mul_pos_left hxu unit_pos_real.le
  have hs : (Real.sqrt x * (unit : ℝ)) ^ 2 = unit * (x * unit) := by
    rw [mul_pow, Real.sq_sqrt hx'.le]
    ring
  apply mem_limits
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) unit_pos_real.le)
    rw [hs]
    apply (rootFloor_bounds hlu.le).1.trans
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left hx.bounds.1 unit_pos_real.le
  · apply le_of_sq_le_sq
    · rw [hs]
      apply le_trans _ (rootFloor_bounds hhu.le).2
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonneg_left hx.bounds.2 unit_pos_real.le
    · simp only [rootFloor, Int.cast_add, Int.cast_one, Int.cast_natCast]
      positivity

private theorem recip_floor {d : ℤ} (hd : 0 < d) :
    ((unit * unit / d : ℤ) : ℝ) ≤ unit * (unit : ℝ) / d ∧
      unit * (unit : ℝ) / d ≤ ((unit * unit / d + 1 : ℤ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast Int.ediv_mul_le (unit * unit) hd.ne'
  · apply (div_le_iff₀ hd').2
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (unit * unit) hd).le

theorem Mem.recipPos (hx : a.Mem x) (ha : 0 < a.lo) : a.recipPos.Mem x⁻¹ := by
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast ha
  have hxu := hl.trans_le hx.bounds.1
  have he : x⁻¹ * (unit : ℝ) = unit * (unit : ℝ) / (x * unit) := by
    rw [mul_div_mul_right _ _ unit_pos_real.ne', div_eq_mul_inv, mul_comm]
  have hu := (mul_pos unit_pos_real unit_pos_real).le
  apply mem_limits
  · rw [he]
    exact (recip_floor (ha.trans_le hx.lo_le_hi)).1.trans
      (div_le_div_of_nonneg_left hu hxu hx.bounds.2)
  · rw [he]
    exact (div_le_div_of_nonneg_left hu hl hx.bounds.1).trans (recip_floor ha).2

/-- The same endpoint test suffices for the semantic nonzero side condition. -/
theorem Mem.ne_of_separated (hx : a.Mem x) (ha : 0 < a.lo ∨ a.hi < 0) : x ≠ 0 := by
  intro hz
  obtain ⟨hl, hh⟩ := hx.bounds
  rw [hz, zero_mul] at hl hh
  have hl' : a.lo ≤ 0 := by exact_mod_cast hl
  have hh' : 0 ≤ a.hi := by exact_mod_cast hh
  exact ha.elim (not_lt.mpr hl') (not_lt.mpr hh')

theorem Mem.recip (hx : a.Mem x) (ha : 0 < a.lo ∨ a.hi < 0) : a.recip.Mem x⁻¹ := by
  unfold B.recip
  split
  · next h =>
      have hneg : 0 < (-a).lo := by
        change 0 < -a.m - a.r
        rw [sub_eq_add_neg, ← neg_add]
        exact neg_pos.mpr h
      simpa only [inv_neg, neg_neg] using (hx.neg.recipPos hneg).neg
  · next h => exact hx.recipPos (ha.resolve_right h)

theorem Mem.div {b : B} {y : ℝ} (hx : a.Mem x) (hy : b.Mem y)
    (hb : 0 < b.lo ∨ b.hi < 0) : (a * b.recip).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.recip hb)

/-! Computation checks at the certificate scale. The signed frame entry is
the lower-left entry of the first input frame. -/

example : (2 : B).root =
    ⟨142034598505272557258853618934352957248723873502702150683037, 1⟩ := by
  decide +kernel

example : (-(2 : B)).recip = ⟨-(2 ^ 195), 1⟩ := by
  decide +kernel

example : frame (-26157453808192) =
    ⟨-26270879790831831141067369830628155046388182702473111093397, 1⟩ := by
  decide +kernel

end Kirchhoff.Certificate.B
