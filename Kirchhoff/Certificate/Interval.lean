module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Integer balls for the real Taylor calculation

A pair of integers stores the midpoint and radius in units of `2⁻¹⁹⁶`.
Products and convolutions first use the finer denominator `2³⁹²`.
Only the final accumulated pair is rounded. Both the signed midpoint
and the nonnegative radius are rounded separately.
-/

namespace Kirchhoff.Certificate

/-- Number of ticks in one unit of the fixed-point format. -/
def unit : ℤ := 2 ^ 196

theorem unit_pos : 0 < unit := by decide

theorem unit_pos_real : (0 : ℝ) < unit := by exact_mod_cast unit_pos

/-- Integer midpoint and error radius. A negative radius denotes the empty set. -/
structure B where
  m : ℤ
  r : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace B

def lo (a : B) : ℤ := a.m - a.r

def hi (a : B) : ℤ := a.m + a.r

def size (a : B) : ℤ := |a.m| + a.r

def inflate (a : B) (e : ℤ) : B := ⟨a.m, a.r + e⟩

def limits (l h : ℤ) : B := ⟨(l + h) / 2, (h - l + 1) / 2⟩

def ofInt (z : ℤ) : B := ⟨unit * z, 0⟩

instance (n : ℕ) : OfNat B n := ⟨ofInt n⟩

instance : Add B := ⟨fun a b => ⟨a.m + b.m, a.r + b.r⟩⟩

instance : Neg B := ⟨fun a => ⟨-a.m, a.r⟩⟩

instance : Sub B := ⟨fun a b => ⟨a.m - b.m, a.r + b.r⟩⟩

/-- Unrounded product, with scale equal to the product of the input scales. -/
def rawMul (a b : B) : B := ⟨a.m * b.m, |a.m| * b.r + a.r * b.size⟩

/-- Return from the product scale to the usual fixed-point scale. -/
def round (a : B) : B := ⟨a.m / unit, a.r / unit + 2⟩

instance : Mul B := ⟨fun a b => (a.rawMul b).round⟩

def square (a : B) : B := a * a

/-- Small integer division truncates the signed midpoint towards zero. -/
def divNat (a : B) (k : ℕ) : B := ⟨a.m.tdiv k, a.r / k + 2⟩

/-- Enclosure of a real quantity already expressed in ticks. -/
def Encloses (a : B) (u : ℝ) : Prop := |u - a.m| ≤ a.r

/-- Enclosure in the fixed-point format. -/
def Mem (a : B) (x : ℝ) : Prop := a.Encloses (x * unit)

variable {a b : B} {x y : ℝ} {l h e : ℤ}

theorem mem_iff : a.Mem x ↔ (a.lo : ℝ) ≤ x * unit ∧ x * unit ≤ (a.hi : ℝ) := by
  simp only [Mem, Encloses, abs_le, lo, hi, Int.cast_sub, Int.cast_add]
  constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith

theorem Mem.bounds (hx : a.Mem x) :
    (a.lo : ℝ) ≤ x * unit ∧ x * unit ≤ (a.hi : ℝ) := mem_iff.mp hx

theorem Mem.radius_nonneg (hx : a.Mem x) : 0 ≤ a.r := by
  have : (0 : ℝ) ≤ a.r := (abs_nonneg _).trans hx
  exact_mod_cast this

theorem Mem.lo_le_hi (hx : a.Mem x) : a.lo ≤ a.hi := by
  exact_mod_cast hx.bounds.1.trans hx.bounds.2

theorem lo_limits (l h : ℤ) : (limits l h).lo ≤ l := by
  simp only [lo, limits]
  omega

theorem hi_limits (l h : ℤ) : h ≤ (limits l h).hi := by
  simp only [hi, limits]
  omega

theorem mem_limits (hl : (l : ℝ) ≤ x * unit) (hh : x * unit ≤ (h : ℝ)) :
    (limits l h).Mem x := by
  apply mem_iff.mpr
  exact ⟨le_trans (by exact_mod_cast lo_limits l h) hl,
    le_trans hh (by exact_mod_cast hi_limits l h)⟩

theorem Encloses.size_le (hx : a.Encloses x) : |x| ≤ (a.size : ℝ) := by
  calc
    |x| = |a.m + (x - a.m)| := by ring_nf
    _ ≤ |(a.m : ℝ)| + |x - a.m| := abs_add_le _ _
    _ ≤ |(a.m : ℝ)| + a.r := add_le_add_right hx _
    _ = (a.size : ℝ) := by simp [size]

theorem Mem.size_le (hx : a.Mem x) : |x| * unit ≤ (a.size : ℝ) := by
  rw [← abs_of_pos unit_pos_real, ← abs_mul]
  exact Encloses.size_le hx

theorem mem_ofInt (z : ℤ) : (ofInt z).Mem (z : ℝ) := by
  simp [Mem, Encloses, ofInt, mul_comm]

theorem mem_zero : (0 : B).Mem 0 := by
  change (ofInt 0).Mem 0
  simpa using mem_ofInt 0

theorem mem_one : (1 : B).Mem 1 := by
  change (ofInt 1).Mem 1
  simpa using mem_ofInt 1

theorem encloses_zero : (0 : B).Encloses 0 := by simpa [Mem] using mem_zero

theorem Encloses.add (hx : a.Encloses x) (hy : b.Encloses y) :
    (a + b).Encloses (x + y) := by
  change |x + y - ((a.m + b.m : ℤ) : ℝ)| ≤ ((a.r + b.r : ℤ) : ℝ)
  rw [Int.cast_add, Int.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Mem.add (hx : a.Mem x) (hy : b.Mem y) : (a + b).Mem (x + y) := by
  rw [Mem, add_mul]
  exact Encloses.add hx hy

theorem Mem.neg (hx : a.Mem x) : (-a).Mem (-x) := by
  change |-x * unit - ((-a.m : ℤ) : ℝ)| ≤ a.r
  rw [neg_mul, Int.cast_neg, neg_sub_neg, abs_sub_comm]
  exact hx

theorem Mem.sub (hx : a.Mem x) (hy : b.Mem y) : (a - b).Mem (x - y) := by
  rw [sub_eq_add_neg]
  have eq : a - b = a + -b := by
    change B.mk (a.m - b.m) (a.r + b.r) = B.mk (a.m + -b.m) (a.r + b.r)
    rw [sub_eq_add_neg]
  rw [eq]
  exact hx.add hy.neg

theorem Mem.inflate (hx : a.Mem x) (he : |y - x| * unit ≤ (e : ℝ)) :
    (a.inflate e).Mem y := by
  change |y * unit - a.m| ≤ ((a.r + e : ℤ) : ℝ)
  rw [Int.cast_add, show y * (unit : ℝ) - a.m = x * unit - a.m + (y - x) * unit by ring]
  rw [← abs_of_pos unit_pos_real, ← abs_mul] at he
  exact (abs_add_le _ _).trans (add_le_add hx he)

theorem Encloses.rawMul (hx : a.Encloses x) (hy : b.Encloses y) :
    (a.rawMul b).Encloses (x * y) := by
  change |x * y - ((a.m * b.m : ℤ) : ℝ)| ≤ ((|a.m| * b.r + a.r * b.size : ℤ) : ℝ)
  rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_abs]
  rw [show x * y - a.m * (b.m : ℝ) = a.m * (y - b.m) + (x - a.m) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul hx hy.size_le (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem Mem.rawMul (hx : a.Mem x) (hy : b.Mem y) :
    (a.rawMul b).Encloses (x * y * unit * unit) := by
  rw [show x * y * (unit : ℝ) * unit = (x * unit) * (y * unit) by ring]
  exact Encloses.rawMul hx hy

/-- Floor rounding (used for shifts) costs at most one output tick. -/
theorem ediv_error (z : ℤ) {k : ℤ} (hk : 0 < k) :
    |(z : ℝ) - (k : ℝ) * ((z / k : ℤ) : ℝ)| ≤ (k : ℝ) := by
  have : |z - k * (z / k)| ≤ k := by
    rw [← Int.emod_def, abs_of_nonneg (Int.emod_nonneg z hk.ne')]
    exact (Int.emod_lt_of_pos z hk).le
  exact_mod_cast this

/-- Truncation towards zero also costs at most one output tick. -/
theorem tdiv_error (z : ℤ) {k : ℤ} (hk : 0 < k) :
    |(z : ℝ) - (k : ℝ) * (z.tdiv k : ℝ)| ≤ (k : ℝ) := by
  have : |z - k * z.tdiv k| ≤ k := by
    rw [← Int.tmod_def]
    have hneg := Int.tmod_lt_of_pos (-z) hk
    rw [Int.neg_tmod] at hneg
    exact abs_le.mpr ⟨neg_le.mp hneg.le, (Int.tmod_lt_of_pos z hk).le⟩
  exact_mod_cast this

/-- The two-tick allowance covers independent errors in both components. -/
theorem Encloses.rescale {k c : ℤ} (hx : a.Encloses (x * k)) (hk : 0 < k)
    (hc : |(a.m : ℝ) - (k : ℝ) * c| ≤ (k : ℝ)) :
    (B.mk c (a.r / k + 2)).Encloses x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  change |x - (c : ℝ)| ≤ ((a.r / k + 2 : ℤ) : ℝ)
  apply (mul_le_mul_iff_right₀ hk').mp
  calc
    (k : ℝ) * |x - c| = |(k : ℝ) * (x - c)| := by rw [abs_mul, abs_of_pos hk']
    _ = |x * k - a.m + (a.m - (k : ℝ) * c)| := by ring_nf
    _ ≤ (a.r : ℝ) + k := (abs_add_le _ _).trans (add_le_add hx hc)
    _ ≤ (k : ℝ) * ((a.r / k + 2 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_ofNat]
      linarith only [(abs_le.mp (ediv_error a.r hk)).2]

theorem mem_round (hx : a.Encloses (x * unit * unit)) : a.round.Mem x :=
  Encloses.rescale hx unit_pos (ediv_error _ unit_pos)

theorem Mem.mul (hx : a.Mem x) (hy : b.Mem y) : (a * b).Mem (x * y) :=
  mem_round (hx.rawMul hy)

theorem Mem.square (hx : a.Mem x) : a.square.Mem (x ^ 2) := by
  rw [pow_two]
  exact hx.mul hx

theorem Mem.divNat {k : ℕ} (hx : a.Mem x) (hk : 0 < k) : (a.divNat k).Mem (x / k) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx' : a.Encloses (x / k * unit * ((k : ℤ) : ℝ)) := by
    rw [Int.cast_natCast, mul_right_comm, div_mul_cancel₀ _ hkr.ne']
    exact hx
  exact hx'.rescale hk' (tdiv_error _ hk')

end B

end Kirchhoff.Certificate
