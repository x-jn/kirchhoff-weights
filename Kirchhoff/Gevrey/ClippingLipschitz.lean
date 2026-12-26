module

public import Kirchhoff.Gevrey.ClippingCore

@[expose] public section

/-!
# Stability at, above and below the clipping threshold

The map sending a vector to its reciprocal with a floor on the squared
norm is globally Lipschitz with constant `b⁻²`. The estimate also controls
pairs on opposite sides of the threshold. The normal row is measured in
operator norm and uses the same orientation in both trials.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions
open scoped RealInnerProductSpace InnerProduct

variable {b K : ℝ} {P Q : Op} {e x y : Plane}

private theorem denom_ineq (b : ℝ) (x y : Plane) :
    (denom b y - denom b x) * (‖x‖ ^ 2 * denom b y - ‖y‖ ^ 2 * denom b x) ≤ 0 := by
  rcases lt_trichotomy (denom b x) (denom b y) with h | h | h
  · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
    have hy := lt_max_iff.mp h
    have hby : b ^ 2 ≤ denom b x := le_max_left _ _
    have hn := hy.resolve_left (not_lt.mpr hby)
    have he : denom b y = ‖y‖ ^ 2 := max_eq_right (hby.trans hn.le)
    rw [he, mul_comm (‖y‖ ^ 2)]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · rw [h, sub_self, zero_mul]
  · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
    have hx := lt_max_iff.mp h
    have hbx : b ^ 2 ≤ denom b y := le_max_left _ _
    have hn := hx.resolve_left (not_lt.mpr hbx)
    have he : denom b x = ‖x‖ ^ 2 := max_eq_right (hbx.trans hn.le)
    rw [he, mul_comm (‖x‖ ^ 2)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem clip_lipschitz (hb : 0 < b) (x y : Plane) :
    ‖clip b x - clip b y‖ ≤ (b ^ 2)⁻¹ * ‖x - y‖ := by
  have hx := denom_pos hb x
  have hy := denom_pos hb y
  have hh :
      (denom b x * denom b y) *
          ((denom b x * denom b y) * ‖clip b x - clip b y‖ ^ 2 - ‖x - y‖ ^ 2) =
        (denom b y - denom b x) * (‖x‖ ^ 2 * denom b y - ‖y‖ ^ 2 * denom b x) := by
    rw [clip, clip, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx.le), Real.norm_of_nonneg (inv_nonneg.mpr hy.le)]
    field_simp
    ring
  have hp := hh.trans_le (denom_ineq b x y)
  have h := sub_nonpos.mp (nonpos_of_mul_nonpos_right hp (mul_pos hx hy))
  rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hb), mul_comm,
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow]
  exact (mul_le_mul_of_nonneg_right (show (b ^ 2) ^ 2 ≤ denom b x * denom b y by
    rw [sq (b ^ 2)]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (sq_nonneg _) hx.le)
      (sq_nonneg _)).trans h

theorem pull_lipschitz (he : ‖e‖ = 1) (P Q : Op) : ‖(P†) e - (Q†) e‖ ≤ ‖P - Q‖ := by
  have h := ((P - Q)†).le_opNorm e
  rw [LinearIsometryEquiv.norm_map, he, mul_one, map_sub] at h
  exact h

theorem z_lipschitz (hb : 0 < b) (he : ‖e‖ = 1) (P Q : Op) :
    ‖z b P e - z b Q e‖ ≤ (b ^ 2)⁻¹ * ‖P - Q‖ :=
  (clip_lipschitz hb _ _).trans
    (mul_le_mul_of_nonneg_left (pull_lipschitz he P Q) (by positivity))

theorem apply_diff (A B : Op) (x y : Plane) :
    ‖A x - B y‖ ≤ ‖A‖ * ‖x - y‖ + ‖A - B‖ * ‖y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A y) _).trans ?_
  rw [← map_sub]
  exact add_le_add (A.le_opNorm _) ((A - B).le_opNorm _)

def headingConst (b K : ℝ) := K * (b ^ 2)⁻¹ + b⁻¹

theorem heading_lipschitz (hb : 0 < b) (he : ‖e‖ = 1) (hp : ‖P‖ ≤ K) (Q : Op) :
    ‖heading b P e - heading b Q e‖ ≤ headingConst b K * ‖P - Q‖ := by
  rw [heading, heading, add_sub_add_left_eq_sub, headingConst, add_mul, mul_assoc,
    mul_comm b⁻¹]
  refine (apply_diff _ _ _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul ((norm_defect P he).trans hp) (z_lipschitz hb he P Q) (norm_nonneg _)
      ((norm_nonneg P).trans hp)
  · rw [← defect_sub]
    exact mul_le_mul (norm_defect _ he) (norm_z hb _ _) (norm_nonneg _) (norm_nonneg _)

theorem shear_lipschitz (hb : 0 < b) (he : ‖e‖ = 1) (hp : ‖P‖ ≤ K) (Q : Op) :
    ‖shear b P e - shear b Q e‖ ≤ headingConst b K * ‖P - Q‖ := by
  refine le_trans ?_ (heading_lipschitz hb he hp Q)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖shear b P e v - shear b Q e v‖ ≤ _
  rw [shear_apply, shear_apply, add_sub_add_left_eq_sub,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [he] using abs_real_inner_le_norm e v) (norm_nonneg _)

private theorem unit_lipschitz (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hxp := zero_lt_one.trans_le hx
  have hyp := zero_lt_one.trans_le hy
  have hh : ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 =
      ‖x - y‖ ^ 2 - (‖x‖ - ‖y‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hyp.le)]
    field_simp
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)).trans
    (hh.trans_le (sub_le_self _ (sq_nonneg _)))

theorem perp_lipschitz (hb : 0 < b) (he : ‖e‖ = 1) (hp : ‖P‖ ≤ K) (Q : Op) :
    ‖perp (shear b P e) e - perp (shear b Q e) e‖ ≤ headingConst b K * ‖P - Q‖ := by
  have h (A : Op) : 1 ≤ ‖J (heading b A e)‖ := by
    rw [LinearIsometryEquiv.norm_map, ← shear_axis he]
    exact one_le_norm_axis (pull_ne_zero (shear_det he b A) he) he
  have hu := unit_lipschitz (h P) (h Q)
  rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at hu
  rw [perp, perp, shear_axis he, shear_axis he]
  change ‖InnerProductSpace.toDual ℝ Plane _ - InnerProductSpace.toDual ℝ Plane _‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hu.trans (heading_lipschitz hb he hp Q)

/-- The residual of the difference in the first trial's boundary row is
controlled by the *second* endpoint size, even when clipping is active. -/
theorem projection_diff (hb : 0 < b) (he : ‖e‖ = 1) (hp : ‖P‖ ≤ K)
    (hx : x ∈ line (shear b P e) e) (hy : y ∈ line (shear b Q e) e) :
    |perp (shear b P e) e (x - y)| ≤ headingConst b K * ‖P - Q‖ * ‖y‖ := by
  have h₁ := (mem_line_iff_perp (pull_ne_zero (shear_det he b P) he)).mp hx
  have h₂ := (mem_line_iff_perp (pull_ne_zero (shear_det he b Q) he)).mp hy
  rw [map_sub, h₁, zero_sub, abs_neg]
  have h₃ := (perp (shear b P e) e - perp (shear b Q e) e).le_opNorm y
  change ‖perp (shear b P e) e y - perp (shear b Q e) e y‖ ≤ _ at h₃
  rw [h₂, sub_zero, Real.norm_eq_abs] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (perp_lipschitz hb he hp Q) (norm_nonneg _))

end Kirchhoff.Cascade.Clipping
