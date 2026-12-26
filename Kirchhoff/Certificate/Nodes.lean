module

public import Kirchhoff.Certificate.Input
public import Kirchhoff.Certificate.Roots
public import Kirchhoff.Certificate.Step
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Initial data on the two-mode energy section

The chart uses the positive low position and zero low velocity. Its two
tangent vectors are obtained by differentiating in the actual frame
directions. The last two columns solve passive equations and need a
nonzero determinant with the corresponding modal pair.

The finite checks below involve only the displayed integer data. Real
enclosure, energy, smoothness and derivative statements are consequences
of these checks for every point of every closed rectangle.
-/

namespace Kirchhoff.Certificate.Section

open Taylor

/-- Time per nominal step. -/
def dt (i : Fin 91) : B := (B.coord (input i).t).divNat 256

def RawChecks (i : Fin 91) : Prop :=
  let r := input i
  3 * nodeDen < r.t ∧ r.t < 4 * nodeDen ∧
  64 * (dt i).size ≤ unit ∧
  |r.a| + |r.b| ≤ frameDen ∧ |r.c| + |r.d| ≤ frameDen ∧ 0 < r.det

instance (i : Fin 91) : Decidable (RawChecks i) := by
  unfold RawChecks
  dsimp only
  infer_instance

theorem raw_checks : ∀ i, RawChecks i := by decide +kernel

theorem det_pos (i : Fin 91) : 0 < (input i).det := (raw_checks i).2.2.2.2.2

theorem dt_size (i : Fin 91) : 64 * (dt i).size ≤ unit := (raw_checks i).2.2.1

/-- The center uses radius zero. The box covers the whole frame rectangle. -/
def boxBall (u : ℤ) (full : Bool) : B :=
  (B.coord u).inflate (if full then radiusNum * 2 ^ 26 else 0)

def yBall (i : Fin 91) (full : Bool) : B := boxBall (input i).y full

def vBall (i : Fin 91) (full : Bool) : B := boxBall (input i).v full

def cArg (i : Fin 91) (full : Bool) : B :=
  let v := vBall i full
  (1 + betaBall) * (1 + betaBall) - 2 * v * v

def cBall (i : Fin 91) (full : Bool) : B := (cArg i full).root

def xArg (i : Fin 91) (full : Bool) : B :=
  let y := yBall i full
  cBall i full - betaBall - y * y

def xBall (i : Fin 91) (full : Bool) : B := (xArg i full).root

/-- Positive lower endpoints justify both roots and both reciprocals.
The two alternatives also certify the passive initialization and the
distinguishing property of row 46. -/
def BoxChecks (i : Fin 91) (full : Bool) : Prop :=
  0 < (cArg i full).lo ∧ 0 < (cBall i full).lo ∧
  0 < (xArg i full).lo ∧ unit < 2 * (xBall i full).lo ∧
  (if i.val = 46 then
    (yBall i full).size * 20 ≤ unit ∧ unit < 10 * (vBall i full).lo
  else
    unit < 10 * (yBall i full).lo ∨ 10 * (yBall i full).hi < -unit)

instance (i : Fin 91) (full : Bool) : Decidable (BoxChecks i full) := by
  unfold BoxChecks
  split <;> infer_instance

set_option maxHeartbeats 3000000 in
theorem box_checks : ∀ i full, BoxChecks i full := by decide +kernel

noncomputable section

def coord (n : ℤ) : ℝ := (n : ℝ) / 2 ^ 170

def frame (n : ℤ) : ℝ := (n : ℝ) / frameDen

def trial (i : Fin 91) : ℝ := coord (input i).t

def radius : ℝ := coord radiusNum

def widthReal (full : Bool) : ℝ := if full then radius else 0

def center (i : Fin 91) : ℝ × ℝ := (coord (input i).y, coord (input i).v)

def point (i : Fin 91) (ξ η : ℝ) : ℝ × ℝ :=
  let r := input i
  ((center i).1 + (frame r.a * ξ + frame r.b * η),
   (center i).2 + (frame r.c * ξ + frame r.d * η))

/-- A point in the axis-aligned box used by the integrator. -/
structure InBox (i : Fin 91) (full : Bool) (y v : ℝ) : Prop where
  y_dist : |y - (center i).1| ≤ widthReal full
  v_dist : |v - (center i).2| ≤ widthReal full

theorem radius_pos : 0 < radius := by
  unfold radius coord
  have h : (0 : ℝ) < radiusNum := by exact_mod_cast (show 0 < radiusNum by decide)
  positivity

theorem mem_dt (i : Fin 91) : (dt i).Mem (trial i / 256) := by
  simpa only [dt, trial, coord, Nat.cast_ofNat] using
    (B.mem_coord (input i).t).divNat (k := 256) (by decide)

theorem trial_bounds (i : Fin 91) : 3 < trial i ∧ trial i < 4 := by
  unfold trial coord
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 170),
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 170)]
  exact_mod_cast (show 3 * (2 : ℤ) ^ 170 < (input i).t ∧
    (input i).t < 4 * 2 ^ 170 from ⟨(raw_checks i).1, (raw_checks i).2.1⟩)

theorem frameDen_pos : (0 : ℝ) < frameDen := by
  exact_mod_cast (show 0 < frameDen by decide)

theorem mem_frame (n : ℤ) : (B.frame n).Mem (frame n) := by
  simpa only [B.frame, frame, show frameDen = 100000000000000 by decide] using
    B.mem_ofRatio n (den := 100000000000000) (by decide)

theorem frame_det_pos (i : Fin 91) :
    0 < frame (input i).a * frame (input i).d - frame (input i).b * frame (input i).c := by
  have hp : (0 : ℝ) < (input i).det := by exact_mod_cast det_pos i
  have hd := frameDen_pos
  calc
    0 < ((input i).det : ℝ) / frameDen ^ 2 := div_pos hp (sq_pos_of_pos hd)
    _ = _ := by simp only [Input.det, Int.cast_sub, Int.cast_mul, frame]; ring

private theorem row_bound {a b : ℤ} (ha : |a| + |b| ≤ frameDen)
    {ξ η : ℝ} (hξ : |ξ| ≤ radius) (hη : |η| ≤ radius) :
    |frame a * ξ + frame b * η| ≤ radius := by
  have hrow : |frame a| + |frame b| ≤ 1 := by
    rw [frame, frame, abs_div, abs_div, abs_of_pos frameDen_pos, ← add_div,
      div_le_one frameDen_pos]
    exact_mod_cast ha
  calc
    _ ≤ |frame a * ξ| + |frame b * η| := abs_add_le _ _
    _ = |frame a| * |ξ| + |frame b| * |η| := by rw [abs_mul, abs_mul]
    _ ≤ |frame a| * radius + |frame b| * radius :=
      add_le_add (mul_le_mul_of_nonneg_left hξ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hη (abs_nonneg _))
    _ = (|frame a| + |frame b|) * radius := by ring
    _ ≤ 1 * radius := mul_le_mul_of_nonneg_right hrow radius_pos.le
    _ = radius := one_mul _

theorem point_inBox (i : Fin 91) {ξ η : ℝ} (hξ : |ξ| ≤ radius) (hη : |η| ≤ radius) :
    InBox i true (point i ξ η).1 (point i ξ η).2 := by
  constructor <;> simp only [point, add_sub_cancel_left]
  · exact row_bound (raw_checks i).2.2.2.1 hξ hη
  · exact row_bound (raw_checks i).2.2.2.2.1 hξ hη

theorem center_inBox (i : Fin 91) (full : Bool) : InBox i full (center i).1 (center i).2 := by
  have hw : 0 ≤ widthReal full := by cases full; exact le_rfl; exact radius_pos.le
  constructor <;> simpa only [sub_self, abs_zero] using hw

variable {i : Fin 91} {full : Bool} {y v : ℝ}

private theorem mem_boxBall {n : ℤ} {z : ℝ} (hz : |z - coord n| ≤ widthReal full) :
    (boxBall n full).Mem z := by
  apply (B.mem_coord n).inflate
  refine (mul_le_mul_of_nonneg_right hz unit_pos_real.le).trans ?_
  cases full
  · simp [widthReal]
  · simp only [widthReal, radius, coord, unit, ite_true, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
    exact le_of_eq (by ring)

theorem InBox.mem_y (hb : InBox i full y v) : (yBall i full).Mem y :=
  mem_boxBall hb.y_dist

theorem InBox.mem_v (hb : InBox i full y v) : (vBall i full).Mem v :=
  mem_boxBall hb.v_dist

private theorem lt_of_lower {a : B} {z : ℝ} (hm : a.Mem z) (hk : unit < 10 * a.lo) :
    1 / 10 < z := by
  have hl : (unit : ℝ) < 10 * (a.lo : ℝ) := by exact_mod_cast hk
  apply lt_of_mul_lt_mul_right _ unit_pos_real.le
  linarith only [hl, hm.bounds.1]

private theorem lt_of_upper {a : B} {z : ℝ} (hm : a.Mem z) (hk : 10 * a.hi < -unit) :
    z < -(1 / 10) := by
  have hh : (10 : ℝ) * (a.hi : ℝ) < -unit := by exact_mod_cast hk
  apply lt_of_mul_lt_mul_right _ unit_pos_real.le
  linarith only [hh, hm.bounds.2]

theorem InBox.marked (hb : InBox i full y v) (hi : i.val = 46) :
    |y| ≤ 1 / 20 ∧ 1 / 10 < v := by
  have hc := (box_checks i full).2.2.2.2
  rw [ite_eq_left hi] at hc
  constructor
  · have hs : ((yBall i full).size : ℝ) * 20 ≤ unit := by exact_mod_cast hc.1
    apply le_of_mul_le_mul_right _ unit_pos_real
    linarith only [hs, hb.mem_y.size_le]
  · exact lt_of_lower hb.mem_v hc.2

theorem InBox.unmarked (hb : InBox i full y v) (hi : i.val ≠ 46) : 1 / 10 < |y| := by
  have hc := (box_checks i full).2.2.2.2
  rw [ite_eq_right hi] at hc
  rcases hc with hl | hh
  · exact (lt_of_lower hb.mem_y hl).trans_le (le_abs_self y)
  · linarith only [lt_of_upper hb.mem_y hh, neg_le_abs y]

theorem InBox.marker (hb : InBox i full y v) : |y| < 1 / 10 ↔ i.val = 46 := by
  constructor
  · exact fun h => Classical.byContradiction fun hi => (hb.unmarked hi).not_ge h.le
  · exact fun hi => (hb.marked hi).1.trans_lt (by norm_num)

theorem InBox.high_pair (hb : InBox i full y v) : (1 / 10 : ℝ) ^ 2 < y ^ 2 + v ^ 2 := by
  by_cases hi : i.val = 46
  · have h : |(1 / 10 : ℝ)| < |v| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact (hb.marked hi).2.trans_le (le_abs_self v)
    linarith only [sq_lt_sq.mpr h, sq_nonneg y]
  · have h : |(1 / 10 : ℝ)| < |y| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact hb.unmarked hi
    linarith only [sq_lt_sq.mpr h, sq_nonneg v]

/-- Stiffness and positive low position on the fixed energy level. -/
def c (v : ℝ) : ℝ := Real.sqrt ((1 + 1 / 2000) ^ 2 - 2 * v ^ 2)

def x (y v : ℝ) : ℝ := Real.sqrt (c v - 1 / 2000 - y ^ 2)

def dx (y v dy dv : ℝ) : ℝ := -(y * dy + v * dv / c v) / x y v

/-- High position and velocity increments in the two input columns. -/
def dyNum (i : Fin 91) (j : Fin 2) : ℤ := if j = 0 then (input i).a else (input i).b

def dvNum (i : Fin 91) (j : Fin 2) : ℤ := if j = 0 then (input i).c else (input i).d

def dy (i : Fin 91) (j : Fin 2) : ℝ := frame (dyNum i j)

def dv (i : Fin 91) (j : Fin 2) : ℝ := frame (dvNum i j)

/-- The modal state is in normalized velocities. -/
def phase (y v : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun k => if k = 0 then x y v else y, fun k => if k = 0 then 0 else v)

def variation (i : Fin 91) (y v : ℝ) (j : Fin 2) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun k => if k = 0 then dx y v (dy i j) (dv i j) else dy i j,
   fun k => if k = 0 then 0 else dv i j)

def passive (i : Fin 91) (k : Fin 2) : ℝ × ℝ :=
  if k = 1 ∧ i.val = 46 then (-1, 0) else (0, 1)

/-- Row order of the second-order system, including both variation columns. -/
def rows {α : Type} (x y x₀ y₀ x₁ y₁ u w : α) (j : Fin 8) : α :=
  match j.val with
  | 0 => x
  | 1 => y
  | 2 => x₀
  | 3 => y₀
  | 4 => x₁
  | 5 => y₁
  | 6 => u
  | _ => w

/-- Physical derivatives are used in the second-order state. -/
def start (i : Fin 91) (y v : ℝ) : State ℝ where
  q := rows (x y v) y (dx y v (dy i 0) (dv i 0)) (dy i 0)
    (dx y v (dy i 1) (dv i 1)) (dy i 1) 0 (if i.val = 46 then -1 else 0)
  d := rows 0 (18 / 5 * v) 0 (18 / 5 * dv i 0) 0 (18 / 5 * dv i 1) 1
    (if i.val = 46 then 0 else 18 / 5)
  integ := fun _ => 0

theorem start_d_zero (i : Fin 91) (y v : ℝ) : (start i y v).d 0 = 0 := rfl

end

def dxBall (i : Fin 91) (full : Bool) (j : Fin 2) : B :=
  let t := yBall i full * B.frame (dyNum i j)
  let u := vBall i full * B.frame (dvNum i j)
  (0 - t - u * (cBall i full).recip) * (xBall i full).recip

def passQ (a : B) : B := if unit < a.size * 20 then 0 else -1

def passD (a f : B) : B := if unit < a.size * 20 then f else 0

/-- Initial interval state for the center or whole-box integration. -/
def initial (i : Fin 91) (full : Bool) : State B where
  q := if full then
    rows (xBall i full) (yBall i full) (dxBall i full 0) (B.frame (dyNum i 0))
      (dxBall i full 1) (B.frame (dyNum i 1))
      (passQ (xBall i full)) (passQ (yBall i full))
    else rows (xBall i full) (yBall i full) 0 0 0 0 0 0
  d := if full then
    rows 0 (gBall * vBall i full) 0 (gBall * B.frame (dvNum i 0))
      0 (gBall * B.frame (dvNum i 1))
      (passD (xBall i full) 1) (passD (yBall i full) gBall)
    else rows 0 (gBall * vBall i full) 0 0 0 0 0 0
  integ := fun _ => 0

variable {i : Fin 91} {full : Bool} {y v : ℝ}

theorem xBall_lo (i : Fin 91) (full : Bool) : 0 < (xBall i full).lo := by
  have h := (box_checks i full).2.2.2.1
  have := unit_pos
  omega

private theorem positive {a : B} {z : ℝ} (hm : a.Mem z) (ha : 0 < a.lo) : 0 < z := by
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast ha
  exact pos_of_mul_pos_left (hl.trans_le hm.bounds.1) unit_pos_real.le

theorem InBox.mem_c_arg (hb : InBox i full y v) :
    (cArg i full).Mem ((1 + 1 / 2000) ^ 2 - 2 * v ^ 2) := by
  have ht : (2 : B).Mem 2 := by
    change (B.ofInt 2).Mem 2
    simpa only [Int.cast_ofNat] using B.mem_ofInt 2
  have hβ := B.mem_one.add mem_betaBall
  rw [sq, sq, ← mul_assoc]
  exact (hβ.mul hβ).sub ((ht.mul hb.mem_v).mul hb.mem_v)

theorem InBox.c_arg_pos (hb : InBox i full y v) : 0 < (1 + 1 / 2000) ^ 2 - 2 * v ^ 2 :=
  positive hb.mem_c_arg (box_checks i full).1

theorem InBox.mem_c (hb : InBox i full y v) : (cBall i full).Mem (c v) :=
  hb.mem_c_arg.root (box_checks i full).1

theorem InBox.c_pos (hb : InBox i full y v) : 0 < c v :=
  Real.sqrt_pos.mpr hb.c_arg_pos

theorem InBox.mem_x_arg (hb : InBox i full y v) :
    (xArg i full).Mem (c v - 1 / 2000 - y ^ 2) := by
  rw [sq]
  exact (hb.mem_c.sub mem_betaBall).sub (hb.mem_y.mul hb.mem_y)

theorem InBox.x_arg_pos (hb : InBox i full y v) : 0 < c v - 1 / 2000 - y ^ 2 :=
  positive hb.mem_x_arg (box_checks i full).2.2.1

theorem InBox.mem_x (hb : InBox i full y v) : (xBall i full).Mem (x y v) :=
  hb.mem_x_arg.root (box_checks i full).2.2.1

theorem InBox.x_pos (hb : InBox i full y v) : 0 < x y v :=
  Real.sqrt_pos.mpr hb.x_arg_pos

theorem InBox.start_x_pos (hb : InBox i full y v) : 0 < (start i y v).q 0 := hb.x_pos

theorem InBox.stiffness (hb : InBox i full y v) :
    1 / 2000 + (x y v ^ 2 + y ^ 2) = c v := by
  unfold x
  rw [Real.sq_sqrt hb.x_arg_pos.le]
  ring

theorem InBox.energy (hb : InBox i full y v) :
    v ^ 2 + 1 / 2000 * (x y v ^ 2 + y ^ 2) + (x y v ^ 2 + y ^ 2) ^ 2 / 2 = 1001 / 2000 := by
  have hs : x y v ^ 2 + y ^ 2 = c v - 1 / 2000 := by linarith only [hb.stiffness]
  have hc : c v ^ 2 = (1 + 1 / 2000) ^ 2 - 2 * v ^ 2 := Real.sq_sqrt hb.c_arg_pos.le
  rw [hs]
  linarith only [hc]

theorem InBox.phase_energy (hb : InBox i full y v) :
    (∑ k, (phase y v).2 k ^ 2) + 1 / 2000 * (∑ k, (phase y v).1 k ^ 2) +
      (∑ k, (phase y v).1 k ^ 2) ^ 2 / 2 = 1001 / 2000 := by
  simpa [phase, Fin.sum_univ_two] using hb.energy

theorem InBox.start_energy (hb : InBox i full y v) :
    (start i y v).d 0 ^ 2 + ((start i y v).d 1 / (18 / 5)) ^ 2 +
    1 / 2000 * ((start i y v).q 0 ^ 2 + (start i y v).q 1 ^ 2) +
    ((start i y v).q 0 ^ 2 + (start i y v).q 1 ^ 2) ^ 2 / 2 = 1001 / 2000 := by
  change 0 ^ 2 + (18 / 5 * v / (18 / 5)) ^ 2 + 1 / 2000 * (x y v ^ 2 + y ^ 2) +
    (x y v ^ 2 + y ^ 2) ^ 2 / 2 = 1001 / 2000
  rw [mul_div_cancel_left₀ v (by norm_num : (18 : ℝ) / 5 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    zero_add]
  exact hb.energy

theorem InBox.mem_dx (hb : InBox i full y v) (j : Fin 2) :
    (dxBall i full j).Mem (dx y v (dy i j) (dv i j)) := by
  have hm := ((B.mem_zero.sub (hb.mem_y.mul (mem_frame (dyNum i j)))).sub
    ((hb.mem_v.mul (mem_frame (dvNum i j))).div hb.mem_c
      (Or.inl (box_checks i full).2.1))).div hb.mem_x (Or.inl (xBall_lo i full))
  rw [show dx y v (dy i j) (dv i j) =
      (0 - y * frame (dyNum i j) - v * frame (dvNum i j) / c v) / x y v by
    unfold dx dy dv
    ring]
  exact hm

private theorem pass_x (i : Fin 91) (full : Bool) : unit < (xBall i full).size * 20 := by
  have h := (box_checks i full).2.2.2.1
  have hr := (center_inBox i full).mem_x.radius_nonneg
  have ha := le_abs_self (xBall i full).m
  have hu := unit_pos
  unfold B.lo at h
  unfold B.size
  omega

private theorem pass_y (i : Fin 91) (full : Bool) :
    unit < (yBall i full).size * 20 ↔ i.val ≠ 46 := by
  have hc := (box_checks i full).2.2.2.2
  by_cases hi : i.val = 46
  · rw [ite_eq_left hi] at hc
    exact iff_of_false (not_lt.mpr hc.1) (not_not.mpr hi)
  rw [ite_eq_right hi] at hc
  refine iff_of_true ?_ hi
  have hr := (center_inBox i full).mem_y.radius_nonneg
  have ha := le_abs_self (yBall i full).m
  have hn := neg_le_abs (yBall i full).m
  have hu := unit_pos
  unfold B.lo B.hi at hc
  unfold B.size
  omega

private theorem point_row {j : Fin 8} (hj : active false j) : j = 0 ∨ j = 1 := by
  have h : j.val < 2 := hj.resolve_left Bool.false_ne_true
  omega

/-- Membership includes both position and physical derivative for every
active row. On a whole box the two integral variables start at zero. -/
theorem InBox.initial_mem (hb : InBox i full y v) :
    (initial i full).Mem (start i y v) full := by
  constructor
  · intro j hj
    cases full
    · rcases point_row hj with rfl | rfl
      · exact hb.mem_x
      · exact hb.mem_y
    · fin_cases j
      · exact hb.mem_x
      · exact hb.mem_y
      · exact hb.mem_dx 0
      · exact mem_frame (dyNum i 0)
      · exact hb.mem_dx 1
      · exact mem_frame (dyNum i 1)
      · change (passQ (xBall i true)).Mem 0
        rw [passQ, ite_eq_left (pass_x i true)]
        exact B.mem_zero
      · change (passQ (yBall i true)).Mem (if i.val = 46 then -1 else 0)
        by_cases hi : i.val = 46
        · rw [passQ, ite_eq_right (mt (pass_y i true).mp (not_not.mpr hi)), ite_eq_left hi]
          exact B.mem_one.neg
        · rw [passQ, ite_eq_left ((pass_y i true).mpr hi), ite_eq_right hi]
          exact B.mem_zero
  · intro j hj
    cases full
    · rcases point_row hj with rfl | rfl
      · exact B.mem_zero
      · exact mem_gBall.mul hb.mem_v
    · fin_cases j
      · exact B.mem_zero
      · exact mem_gBall.mul hb.mem_v
      · exact B.mem_zero
      · exact mem_gBall.mul (mem_frame (dvNum i 0))
      · exact B.mem_zero
      · exact mem_gBall.mul (mem_frame (dvNum i 1))
      · change (passD (xBall i true) 1).Mem 1
        rw [passD, ite_eq_left (pass_x i true)]
        exact B.mem_one
      · change (passD (yBall i true) gBall).Mem (if i.val = 46 then 0 else 18 / 5)
        by_cases hi : i.val = 46
        · rw [passD, ite_eq_right (mt (pass_y i true).mp (not_not.mpr hi)), ite_eq_left hi]
          exact B.mem_zero
        · rw [passD, ite_eq_left ((pass_y i true).mpr hi), ite_eq_right hi]
          exact mem_gBall
  · intro _ _
    exact B.mem_zero

/-- The complementary passive vectors have uniformly separated determinant.
The exceptional row uses the high velocity in place of the high position. -/
theorem InBox.passive_det (hb : InBox i full y v) (k : Fin 2) :
    1 / 10 < |(phase y v).1 k * (passive i k).2 - (phase y v).2 k * (passive i k).1| := by
  fin_cases k
  · have h : (unit : ℝ) < 2 * ((xBall i full).lo : ℝ) := by
      exact_mod_cast (box_checks i full).2.2.2.1
    have hl : 1 / 10 < x y v := by
      apply lt_of_mul_lt_mul_right _ unit_pos_real.le
      linarith only [hb.mem_x.bounds.1, unit_pos_real, h]
    simpa [phase, passive] using hl.trans_le (le_abs_self _)
  · by_cases hi : i.val = 46
    · simpa [phase, passive, hi] using (hb.marked hi).2.trans_le (le_abs_self _)
    · simpa [phase, passive, hi] using hb.unmarked hi

theorem InBox.passive_det_ne (hb : InBox i full y v) (k : Fin 2) :
    (phase y v).1 k * (passive i k).2 - (phase y v).2 k * (passive i k).1 ≠ 0 :=
  abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 10).trans (hb.passive_det k))

/-- Smoothness of the local chart on the positive branch. -/
theorem InBox.contDiffAt_phase (hb : InBox i full y v) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => phase p.1 p.2) (y, v) := by
  have hy : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => p.1) (y, v) := contDiff_fst.contDiffAt
  have hv : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => p.2) (y, v) := contDiff_snd.contDiffAt
  have hc : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => c p.2) (y, v) :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hv.pow 2))).sqrt hb.c_arg_pos.ne'
  have hx : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => x p.1 p.2) (y, v) :=
    ((hc.sub contDiffAt_const).sub (hy.pow 2)).sqrt hb.x_arg_pos.ne'
  have h₁ : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => (phase p.1 p.2).1) (y, v) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact hx
    · exact hy
  have h₂ : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => (phase p.1 p.2).2) (y, v) := by
    apply contDiffAt_pi.mpr
    intro k
    fin_cases k
    · exact contDiffAt_const
    · exact hv
  exact h₁.prodMk h₂

/-- Differentiating the low coordinate along any differentiable path through
the section yields the expression enclosed by the interval calculation. -/
theorem InBox.hasDerivAt_x {Y V : ℝ → ℝ} {s dy' dv' : ℝ}
    (hb : InBox i full (Y s) (V s)) (hy : HasDerivAt Y dy' s) (hv : HasDerivAt V dv' s) :
    HasDerivAt (fun t => x (Y t) (V t)) (dx (Y s) (V s) dy' dv') s := by
  have hc := (((hv.fun_pow 2).const_mul 2).const_sub ((1 + 1 / 2000) ^ 2)).sqrt
    hb.c_arg_pos.ne'
  have hx := ((hc.sub_const (1 / 2000)).fun_sub (hy.fun_pow 2)).sqrt hb.x_arg_pos.ne'
  apply hx.congr_deriv
  simp only [dx, x, c, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem InBox.hasDerivAt_phase {Y V : ℝ → ℝ} {s : ℝ}
    (hb : InBox i full (Y s) (V s)) (j : Fin 2)
    (hy : HasDerivAt Y (dy i j) s) (hv : HasDerivAt V (dv i j) s) :
    HasDerivAt (fun t => phase (Y t) (V t)) (variation i (Y s) (V s) j) s := by
  have h₁ : HasDerivAt (fun t => (phase (Y t) (V t)).1) (variation i (Y s) (V s) j).1 s := by
    apply hasDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact hb.hasDerivAt_x hy hv
    · exact hy
  have h₂ : HasDerivAt (fun t => (phase (Y t) (V t)).2) (variation i (Y s) (V s) j).2 s := by
    apply hasDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hv
  exact h₁.prodMk h₂

/-- Both columns give the actual differential of the chart evaluated on
the input frame, in normalized velocities. -/
theorem InBox.fderiv_phase (hb : InBox i full y v) (j : Fin 2) :
    fderiv ℝ (fun p : ℝ × ℝ => phase p.1 p.2) (y, v) (dy i j, dv i j) =
      variation i y v j := by
  let Y : ℝ → ℝ := fun t => y + t * dy i j
  let V : ℝ → ℝ := fun t => v + t * dv i j
  have hy : HasDerivAt Y (dy i j) 0 := by
    simpa only [Y, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (dy i j)).const_add y)
  have hv : HasDerivAt V (dv i j) 0 := by
    simpa only [V, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (dv i j)).const_add v)
  have hb' : InBox i full (Y 0) (V 0) := by simpa [Y, V] using hb
  have hf := (hb'.contDiffAt_phase.differentiableAt (by simp)).hasFDerivAt
  have he := (hf.comp_hasDerivAt (f := fun t => (Y t, V t)) 0 (hy.prodMk hv)).unique
    (hb'.hasDerivAt_phase j hy hv)
  simpa [Y, V] using he

/-- Partial derivatives in the rectangle variables agree with the ordered
columns of the supplied input frame. -/
theorem point_variations (i : Fin 91) {ξ η : ℝ} (hξ : |ξ| ≤ radius) (hη : |η| ≤ radius) :
    HasDerivAt (fun t => phase (point i t η).1 (point i t η).2)
        (variation i (point i ξ η).1 (point i ξ η).2 0) ξ ∧
    HasDerivAt (fun t => phase (point i ξ t).1 (point i ξ t).2)
        (variation i (point i ξ η).1 (point i ξ η).2 1) η := by
  have hb := point_inBox i hξ hη
  constructor
  · apply InBox.hasDerivAt_phase (Y := fun t => (point i t η).1)
      (V := fun t => (point i t η).2) hb
    · exact ((((hasDerivAt_id' ξ).const_mul (frame (input i).a)).add_const
        (frame (input i).b * η)).const_add (center i).1).congr_deriv (mul_one _)
    · exact ((((hasDerivAt_id' ξ).const_mul (frame (input i).c)).add_const
        (frame (input i).d * η)).const_add (center i).2).congr_deriv (mul_one _)
  · apply InBox.hasDerivAt_phase (Y := fun t => (point i ξ t).1)
      (V := fun t => (point i ξ t).2) hb
    · exact ((((hasDerivAt_id' η).const_mul (frame (input i).b)).const_add
        (frame (input i).a * ξ)).const_add (center i).1).congr_deriv (mul_one _)
    · exact ((((hasDerivAt_id' η).const_mul (frame (input i).d)).const_add
        (frame (input i).c * ξ)).const_add (center i).2).congr_deriv (mul_one _)

theorem start_base (i : Fin 91) (y v : ℝ) (k : Fin 2) :
    (start i y v).q (base k) = (phase y v).1 k ∧
    (start i y v).d (base k) = h k * (phase y v).2 k := by
  fin_cases k
  · exact ⟨rfl, (mul_zero _).symm⟩
  · exact ⟨rfl, rfl⟩

theorem start_variation (i : Fin 91) (y v : ℝ) (j : Fin 2) :
    (start i y v).q (left j) = (variation i y v j).1 0 ∧
    (start i y v).d (left j) = h 0 * (variation i y v j).2 0 ∧
    (start i y v).q (right j) = (variation i y v j).1 1 ∧
    (start i y v).d (right j) = h 1 * (variation i y v j).2 1 := by
  fin_cases j <;> exact ⟨rfl, (mul_zero _).symm, rfl, rfl⟩

theorem start_passive (i : Fin 91) (y v : ℝ) (k : Fin 2) :
    (start i y v).q ⟨6 + k.val, by omega⟩ = (passive i k).1 ∧
    (start i y v).d ⟨6 + k.val, by omega⟩ = h k * (passive i k).2 := by
  fin_cases k
  · exact ⟨rfl, (mul_one _).symm⟩
  · by_cases hi : i.val = 46 <;> simp [start, rows, passive, h, hi]

theorem center_mem (i : Fin 91) :
    (initial i false).Mem (start i (center i).1 (center i).2) false :=
  (center_inBox i false).initial_mem

theorem rectangle_mem (i : Fin 91) {ξ η : ℝ} (hξ : |ξ| ≤ radius) (hη : |η| ≤ radius) :
    (initial i true).Mem (start i (point i ξ η).1 (point i ξ η).2) true :=
  (point_inBox i hξ hη).initial_mem

end Kirchhoff.Certificate.Section
