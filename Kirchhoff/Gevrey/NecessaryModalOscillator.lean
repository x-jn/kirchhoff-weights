module

public import Kirchhoff.Gevrey.NecessaryModalCore

@[expose] public section

/-!
# Logarithmic derivative of the adiabatic quantity

We first differentiate the unnormalized energy and then divide by the
square root of the stiffness. The derivative of the corrected logarithm
contains the cancellation with the derivative of the product q p.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T t : ℝ} {n : ℕ}

def y (X : Flow) (n : ℕ) (t : ℝ) := X.p n t ^ 2 + X.c t * freq n ^ 2 * X.q n t ^ 2

def tilt (X : Flow) (n : ℕ) (t : ℝ) := X.p n t ^ 2 - X.c t * freq n ^ 2 * X.q n t ^ 2

def D (X : Flow) (n : ℕ) (t : ℝ) := X.y n t / √(X.c t)

def angleCos (X : Flow) (n : ℕ) (t : ℝ) := X.tilt n t / X.y n t

def ratio (X : Flow) (n : ℕ) (t : ℝ) := X.q n t * X.p n t / X.D n t

def correctedLog (X : Flow) (n : ℕ) (t : ℝ) := log (X.D n t) + X.b t * X.ratio n t

namespace Valid

theorem e_le_y (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) : X.e n t ≤ X.y n t := by
  unfold e y
  linarith only [mul_le_mul_of_nonneg_right (h.lower _ ht)
    (mul_nonneg (sq_nonneg (freq n)) (sq_nonneg (X.q n t)))]

theorem D_pos (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) : 0 < X.D n t :=
  div_pos (he.trans_le (h.e_le_y _ ht)) (Real.sqrt_pos_of_pos (h.c_pos ht))

theorem D_comparison (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    X.e n t ≤ √X.C * X.D n t ∧ X.D n t ≤ √X.C * X.e n t := by
  have hc := h.c_pos ht
  have hC := Real.sqrt_le_sqrt (h.upper _ ht)
  have he := X.e_nonneg n t
  have hy := h.e_le_y n ht
  have hD : 0 ≤ X.D n t := div_nonneg (he.trans hy) (Real.sqrt_nonneg _)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hC hD)
    rwa [D, mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hc).ne']
  · apply le_trans _ (mul_le_mul_of_nonneg_right hC he)
    rw [D, div_le_iff₀ (Real.sqrt_pos_of_pos hc), mul_right_comm, Real.mul_self_sqrt hc.le, y, e]
    linarith only [mul_le_mul_of_nonneg_right (h.lower _ ht) (sq_nonneg (X.p n t))]

theorem angle_abs (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) :
    |X.angleCos n t| ≤ 1 := by
  have hc := h.c_pos ht
  have hy := he.trans_le (h.e_le_y _ ht)
  rw [angleCos, abs_div, abs_of_pos hy, div_le_iff₀ hy, one_mul, abs_le, y, tilt]
  constructor <;> linarith only [sq_nonneg (X.p n t),
    mul_nonneg (mul_nonneg hc.le (sq_nonneg (freq n))) (sq_nonneg (X.q n t))]

theorem ratio_abs (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) :
    |X.ratio n t| ≤ 1 / (2 * freq n) := by
  have hc := h.c_pos ht
  have hf := freq_pos n
  have hd := h.D_pos ht he
  have ha := sq_nonneg (X.p n t + √(X.c t) * freq n * X.q n t)
  have hb := sq_nonneg (X.p n t - √(X.c t) * freq n * X.q n t)
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le] at ha
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le] at hb
  rw [ratio, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity), one_mul, D,
    le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < 2 * freq n),
    ← abs_mul, ← abs_of_pos (by positivity : 0 < √(X.c t)), ← abs_mul, abs_le, y]
  constructor <;> linarith only [ha, hb]

theorem y_deriv (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (X.y n) (X.z t * freq n ^ 2 * X.q n t ^ 2) (Ici 0) t := by
  apply (((h.dp n _ ht).fun_pow 2).fun_add
    (((h.dc _ ht).mul_const (freq n ^ 2)).mul ((h.dq n _ ht).fun_pow 2))).congr_deriv
  push_cast
  ring

theorem D_deriv (h : X.Valid T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (X.D n) (-(X.b t) * X.tilt n t) (Ici 0) t := by
  have hc := h.c_pos ht
  apply ((h.y_deriv n ht).div ((h.dc _ ht).sqrt hc.ne') (Real.sqrt_pos_of_pos hc).ne').congr_deriv
  unfold b y tilt
  field_simp
  simp only [Real.sq_sqrt hc.le]
  ring

theorem correction_id (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) :
    X.correction 0 t - X.b t * ((-X.b t * X.tilt n t) / X.D n t) =
      X.correction (X.angleCos n t) t := by
  have hc := h.c_pos ht
  have hy := he.trans_le (h.e_le_y _ ht)
  unfold correction b D angleCos
  field_simp
  ring

theorem corrected_deriv (h : X.Valid T) (ht : t ∈ Ico 0 T) (he : 0 < X.e n t) :
    HasDerivWithinAt (X.correctedLog n)
      (X.correction (X.angleCos n t) t * X.ratio n t) (Ici 0) t := by
  have hp : HasDerivWithinAt (fun u => X.q n u * X.p n u) (X.tilt n t) (Ici 0) t := by
    apply ((h.dq n _ ht).mul (h.dp n _ ht)).congr_deriv
    unfold tilt
    ring
  have hD := h.D_deriv n ht
  have hd := h.D_pos ht he
  apply ((hD.log hd.ne').fun_add ((h.b_deriv ht).mul (hp.div hD hd.ne'))).congr_deriv
  rw [← h.correction_id ht he]
  unfold ratio
  simp only [Pi.div_apply]
  field_simp
  ring

end Valid

end Kirchhoff.Necessary.Flow
