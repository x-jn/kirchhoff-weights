module

public import Kirchhoff.Certificate.TableData
public import Kirchhoff.Certificate.Interval

@[expose] public section

/-! # Endpoint semantics and exact interval operations -/

namespace Kirchhoff.Certificate.Table.I

/-- Membership before dividing endpoints by their common denominator. -/
def Holds (t : I) (x : ℝ) : Prop := (t.lo : ℝ) ≤ x ∧ x ≤ (t.hi : ℝ)

/-- Membership for the raw endpoints of the real Taylor calculation. -/
def Mem (t : I) (x : ℝ) : Prop := t.Holds (x * unit)

theorem of_ball {b : B} {x : ℝ} (h : b.Mem x) : Mem ⟨b.lo, b.hi⟩ x := h.bounds

def point (z : ℤ) : I := ⟨z, z⟩

def add (s t : I) : I := ⟨s.lo + t.lo, s.hi + t.hi⟩

def scale (t : I) (z : ℤ) : I :=
  if z < 0 then ⟨z * t.hi, z * t.lo⟩ else ⟨z * t.lo, z * t.hi⟩

/-- For a well-ordered interval this is the maximum absolute endpoint. -/
def mag (t : I) : ℤ := max 0 (max (-t.lo) t.hi)

/-- Sign used to put the nonvanishing diagonal interval on the positive axis. -/
def sgn (t : I) : ℤ := if 0 < t.lo then 1 else -1

def aligned (t : I) : I := t.scale t.sgn

variable {s t : I} {x y : ℝ}

theorem holds_point (z : ℤ) : (point z).Holds z := ⟨le_rfl, le_rfl⟩

theorem Holds.add (hs : s.Holds x) (ht : t.Holds y) :
    (s.add t).Holds (x + y) := by
  simpa only [Holds, I.add, Int.cast_add] using
    And.intro (add_le_add hs.1 ht.1) (add_le_add hs.2 ht.2)

theorem Holds.scale (ht : t.Holds x) (z : ℤ) :
    (t.scale z).Holds (z * x) := by
  unfold I.scale
  split
  · next hz =>
      have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz.le
      simpa only [Holds, Int.cast_mul] using
        And.intro (mul_le_mul_of_nonpos_left ht.2 h) (mul_le_mul_of_nonpos_left ht.1 h)
  · next hz =>
      have h : (0 : ℝ) ≤ z := by exact_mod_cast le_of_not_gt hz
      simpa only [Holds, Int.cast_mul] using
        And.intro (mul_le_mul_of_nonneg_left ht.1 h) (mul_le_mul_of_nonneg_left ht.2 h)

theorem Holds.abs_le (h : t.Holds x) : |x| ≤ (t.mag : ℝ) := by
  have hl : (-t.lo : ℤ) ≤ t.mag := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr : t.hi ≤ t.mag := le_trans (le_max_right _ _) (le_max_right _ _)
  refine _root_.abs_le.mpr ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩
  · exact_mod_cast neg_le.mp hl
  · exact_mod_cast hr

theorem mag_nonneg (t : I) : (0 : ℝ) ≤ t.mag := by
  exact_mod_cast (le_max_left 0 (max (-t.lo) t.hi))

theorem abs_sgn (t : I) : |(t.sgn : ℝ)| = 1 := by
  unfold sgn
  split <;> simp

end Kirchhoff.Certificate.Table.I
