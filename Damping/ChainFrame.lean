module

public import Damping.ChainMatrix
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coordinates along a nonvanishing active oscillator
The ordered columns are the active pair and its clockwise perpendicular
divided by its squared radius. The determinant is minus one.
-/

noncomputable section
namespace Damping.Chain

open Filter Matrix
open scoped Topology

def rad (q : Pair) : ℝ := q.1^2 + q.2^2
def perp (q : Pair) : Pair := (q.2 / rad q, -q.1 / rad q)
def coord (q w : Pair) : Pair :=
  ((q.1*w.1+q.2*w.2)/rad q, q.2*w.1-q.1*w.2)

def frame (q : Pair) : Mat := !![q.1, (perp q).1; q.2, (perp q).2]
def unframe (q : Pair) : Mat := !![q.1/rad q, q.2/rad q; q.2, -q.1]

theorem det_frame {q : Pair} (hq : rad q ≠ 0) : (frame q).det = -1 := by
  rw [frame, Matrix.det_fin_two_of]
  simp only [perp]
  field_simp
  unfold rad
  ring

theorem det_unframe {q : Pair} (hq : rad q ≠ 0) : (unframe q).det = -1 := by
  rw [unframe, Matrix.det_fin_two_of]
  field_simp
  unfold rad
  ring

theorem frame_unframe {q : Pair} (hq : rad q ≠ 0) : frame q * unframe q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, unframe, perp, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> unfold rad <;> ring

@[simp] theorem frame_10 (q : Pair) : move (frame q) (1,0) = q := by simp [move,frame]
@[simp] theorem frame_01 (q : Pair) : move (frame q) (0,1) = perp q := by simp [move,frame]

theorem move_unframe (q w : Pair) : move (unframe q) w = coord q w := by
  ext <;> simp [move, unframe, coord] <;> ring

theorem frame_coord {q : Pair} (hq : rad q ≠ 0) (z : Pair) :
    move (frame q) (coord q z) = z := by
  rw [← move_unframe, ← move_mul, frame_unframe hq, move_one]

theorem coord_zero {q w : Pair} (hq : rad q ≠ 0) (h : coord q w = 0) : w = 0 := by
  rw [← frame_coord hq w, h]
  simp [move]

theorem coord_self {q : Pair} (hq : rad q ≠ 0) : coord q q = (1,0) := by
  ext
  · change (q.1 * q.1 + q.2 * q.2) / rad q = 1
    rw [← sq, ← sq, show q.1^2 + q.2^2 = rad q from rfl, div_self hq]
  · simp [coord,mul_comm]

theorem coord_perp {q : Pair} (hq : rad q ≠ 0) : coord q (perp q) = (0,1) := by
  apply Prod.ext
  · change (q.1 * (q.2 / rad q) + q.2 * (-q.1 / rad q)) / rad q = 0
    ring
  · change q.2 * (q.2 / rad q) - q.1 * (-q.1 / rad q) = 1
    field_simp
    unfold rad
    ring

theorem coord_sign {s : ℝ} (hs : s^2 = 1) (q w : Pair) :
    coord (s • q) w = s • coord q w := by
  ext <;> simp [coord, rad, mul_pow, hs] <;> ring

/-- The product in frame coordinates admits a bound independent of the
radius. In particular no bound on the inverse change of frame is needed
in the argument excluding a two-sided decaying solution. -/
theorem product_bound (q w : Pair) :
    |(coord q w).1 * (coord q w).2| ≤ rad w := by
  have hw : 0 ≤ rad w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq : 0 ≤ rad q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hq.eq_or_lt with h|h
  · simp [coord, ← h, hw]
  simp only [coord, div_mul_eq_mul_div, abs_div, abs_of_pos h]
  rw [div_le_iff₀ h, abs_le]
  unfold rad
  let x := q.1*w.1+q.2*w.2
  let y := q.2*w.1-q.1*w.2
  have H : (w.1^2+w.2^2)*(q.1^2+q.2^2) = x^2+y^2 := by dsimp [x,y]; ring
  rw [H]
  constructor <;>
    nlinarith only [sq_nonneg x, sq_nonneg y, sq_nonneg (x-y), sq_nonneg (x+y)]

theorem tendsto_product {ι : Type*} {l : Filter ι} (q : ι → Pair) {w : ι → Pair}
    (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun i => (coord (q i) (w i)).1 * (coord (q i) (w i)).2) l (𝓝 0) := by
  have ht : Tendsto (fun i => rad (w i)) l (𝓝 0) := by
    simpa [rad] using (hw.fst_nhds.pow 2).add (hw.snd_nhds.pow 2)
  exact squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact product_bound _ _) ht

abbrev Operator := Pair →L[ℝ] Pair

def mat (T : Operator) : Mat :=
  !![(T (1,0)).1,(T (0,1)).1; (T (1,0)).2,(T (0,1)).2]

theorem move_mat (T : Operator) (z : Pair) : move (mat T) z = T z := by
  have h : z.1 • ((1,0) : Pair) + z.2 • ((0,1) : Pair) = z := by ext <;> simp
  calc
    _ = z.1 • T (1,0) + z.2 • T (0,1) := by
      ext <;> simp [move,mat,mul_comm]
    _ = _ := by rw [← map_smul, ← map_smul, ← map_add, h]

def changed (q r : Pair) (T : Operator) : Mat := unframe r * mat T * frame q

theorem changed_det {q r : Pair} {T : Operator} (hq : rad q ≠ 0) (hr : rad r ≠ 0)
    (hT : (mat T).det = 1) : (changed q r T).det = 1 := by
  simp [changed, Matrix.det_mul, det_unframe hr, det_frame hq, hT]

theorem move_changed (q r : Pair) (T : Operator) (z : Pair) :
    move (changed q r T) z = coord r (T (move (frame q) z)) := by
  rw [changed, move_mul, move_mul, move_mat, move_unframe]

theorem move_changed_coord {q : Pair} (hq : rad q ≠ 0) (r : Pair) (T : Operator) (z : Pair) :
    move (changed q r T) (coord q z) = coord r (T z) := by
  rw [move_changed, frame_coord hq]

theorem changed_first (q r : Pair) (T : Operator) :
    (changed q r T 0 0,changed q r T 1 0) = coord r (T q) := by
  have h := move_changed q r T (1,0)
  rw [frame_10] at h
  simpa [move] using h

theorem changed_second (q r : Pair) (T : Operator) :
    (changed q r T 0 1,changed q r T 1 1) = coord r (T (perp q)) := by
  have h := move_changed q r T (0,1)
  rw [frame_01] at h
  simpa [move] using h

theorem trace_changed {q : Pair} (hq : rad q ≠ 0) (T : Operator) :
    (changed q q T).trace = (mat T).trace := by
  rw [changed, Matrix.trace_mul_cycle, frame_unframe hq, one_mul]

theorem move_ext {M N : Mat} (h : ∀ z, move M z = move N z) : M = N := by
  have a := h (1,0)
  have b := h (0,1)
  simp [move] at a b
  ext i j
  fin_cases i <;> fin_cases j
  · exact a.1
  · exact b.1
  · exact a.2
  · exact b.2

theorem changed_product {q r s : Pair} (hr : rad r ≠ 0) (T U : Operator) :
    changed r s U * changed q r T = changed q s (U.comp T) := by
  apply move_ext
  intro z
  rw [move_mul, move_changed, move_changed, frame_coord hr, move_changed]
  rfl

end Damping.Chain
