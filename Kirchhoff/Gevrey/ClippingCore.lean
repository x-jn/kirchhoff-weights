module

public import Kirchhoff.Cascade.BandTransport

@[expose] public section

/-!
# Boundary directions without a lower bound on a passive row

The actual transfer divided by its positive growth factor is `P`. Its row
in the prescribed unit direction `e` may vanish. The vector `z` uses a
positive floor in the denominator. The missing scalar projection is put
back only at the inner endpoint. A shear represents the resulting axis in
the same boundary equations as the unmodified transfer.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Products
open scoped RealInnerProductSpace InnerProduct Topology

local instance : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {b : ℝ} {P Q : Op} {e x y : Plane}

/-- The floor applies to the squared norm. -/
def denom (b : ℝ) (x : Plane) : ℝ := max (b ^ 2) (‖x‖ ^ 2)

def clip (b : ℝ) (x : Plane) : Plane := (denom b x)⁻¹ • x

def z (b : ℝ) (P : Op) (e : Plane) : Plane := clip b ((P†) e)

def heading (b : ℝ) (P : Op) (e : Plane) : Plane := e + defect P e (z b P e)

/-- A determinant-one shear with the new boundary direction. Only the
boundary row uses this operator. Every passive step still uses its own
physical transfer. -/
def shear (b : ℝ) (P : Op) (e : Plane) : Op :=
  1 + (innerSL ℝ e).smulRight (heading b P e - e)

theorem denom_pos (hb : 0 < b) (x : Plane) : 0 < denom b x :=
  (sq_pos_of_pos hb).trans_le (le_max_left _ _)

theorem norm_clip (hb : 0 < b) (x : Plane) : ‖clip b x‖ ≤ b⁻¹ := by
  have hd := denom_pos hb x
  rw [clip, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul,
    ← one_div b, div_le_div_iff₀ hd hb, one_mul]
  have hx : ‖x‖ ^ 2 ≤ denom b x := le_max_right _ _
  have hy : b ^ 2 ≤ denom b x := le_max_left _ _
  nlinarith only [hx, hy, sq_nonneg (‖x‖ - b)]

theorem norm_z (hb : 0 < b) (P : Op) (e : Plane) : ‖z b P e‖ ≤ b⁻¹ :=
  norm_clip hb _

/-- The unfilled endpoint is missing a fraction between zero and one of
the prescribed scalar projection. -/
theorem fraction (hb : 0 < b) (P : Op) (e : Plane) :
    ⟪e, P (z b P e)⟫ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, z, clip, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← div_eq_inv_mul]
  have hd := denom_pos hb ((P†) e)
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr (le_max_right _ _)⟩

theorem z_exact (hb : 0 < b) (h : b ≤ ‖(P†) e‖) : z b P e = zStar P e := by
  have hl := pow_le_pow_left₀ hb.le h 2
  rw [z, clip, denom, max_eq_right hl, zStar]

theorem heading_exact (hb : 0 < b) (h : b ≤ ‖(P†) e‖) :
    heading b P e = axis P e := by
  have hn := norm_pos_iff.mp (hb.trans_le h)
  rw [heading, z_exact hb h, defect_zStar hn, add_sub_cancel]

theorem projected (he : ‖e‖ = 1) (b : ℝ) (P : Op) :
    ⟪e, heading b P e⟫ = 1 := by
  rw [heading, defect_apply, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

theorem heading_bound (hb : 0 < b) (P : Op) (e : Plane) :
    ‖heading b P e - e‖ ≤ ‖defect P e‖ / b := by
  rw [heading, add_sub_cancel_left, div_eq_mul_inv]
  exact ((defect P e).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_z hb _ _) (norm_nonneg _))

theorem heading_residual (hb : 0 < b) (he : ‖e‖ = 1) (P : Op) :
    ‖heading b P e - P (z b P e)‖ ≤ 1 := by
  have h := fraction hb P e
  rw [heading, defect_apply, show e + (P (z b P e) - ⟪e, P (z b P e)⟫ • e) - P (z b P e) =
      (1 - ⟪e, P (z b P e)⟫) • e by rw [sub_smul, one_smul]; abel,
    norm_smul, he, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
  exact sub_le_self _ h.1

theorem shear_apply (b : ℝ) (P : Op) (e x : Plane) :
    shear b P e x = x + ⟪e, x⟫ • (heading b P e - e) := rfl

theorem shear_e (he : ‖e‖ = 1) (b : ℝ) (P : Op) : shear b P e e = heading b P e := by
  rw [shear_apply, real_inner_self_eq_norm_sq, he, one_pow, one_smul, add_sub_cancel]

theorem shear_J (b : ℝ) (P : Op) (e : Plane) : shear b P e (J e) = J e := by
  have h : ⟪e, J e⟫ = 0 := by
    rw [real_inner_comm]
    exact orient.inner_rightAngleRotation_self _
  rw [shear_apply, h, zero_smul, add_zero]

theorem shear_det (he : ‖e‖ = 1) (b : ℝ) (P : Op) : (shear b P e).det = 1 := by
  have harea (x : Plane) : orient.areaForm x (J e) = ⟪e, x⟫ := by
    rw [← orient.inner_rightAngleRotation_left]
    exact (J.inner_map_map x e).trans (real_inner_comm e x)
  have h := area_map (shear b P e) e (J e)
  rw [shear_e he, shear_J, harea, harea, projected he, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one] at h
  exact h.symm

theorem shear_pull (he : ‖e‖ = 1) (b : ℝ) (P : Op) : ((shear b P e)†) e = e := by
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, shear_apply, inner_add_right,
    real_inner_smul_right, inner_sub_right, projected he, real_inner_self_eq_norm_sq, he]
  ring

theorem shear_axis (he : ‖e‖ = 1) (b : ℝ) (P : Op) :
    axis (shear b P e) e = heading b P e := by
  rw [axis, zStar, shear_pull he, he, one_pow, inv_one, one_smul, shear_e he]

theorem mem_line (he : ‖e‖ = 1) (b : ℝ) (P : Op) (x : Plane) :
    x ∈ line (shear b P e) e ↔ x = ⟪e, x⟫ • heading b P e := by
  rw [mem_line_iff (pull_ne_zero (shear_det he b P) he), shear_axis he]

theorem line_exact (hb : 0 < b) (he : ‖e‖ = 1) (h : b ≤ ‖(P†) e‖) :
    line (shear b P e) e = line P e := by
  rw [line, shear_axis he, heading_exact hb h, line]

theorem perp_exact (hb : 0 < b) (he : ‖e‖ = 1) (h : b ≤ ‖(P†) e‖) :
    perp (shear b P e) e = perp P e := by
  rw [perp, shear_axis he, heading_exact hb h, perp]

/-- Uniform closeness of the scalar boundary row, even when the product
has no lower norm bound and the clipping is active. -/
theorem perp_defect (hb : 0 < b) (he : ‖e‖ = 1) (P : Op) :
    ‖perp (shear b P e) e - perp 1 e‖ ≤ 2 * (‖defect P e‖ / b) := by
  have h₁ := perp_error he (pull_ne_zero (shear_det he b P) he)
  have h₂ : perp 1 e = innerSL ℝ (J e) := by
    rw [perp, (empty_band he).2.1, he, inv_one, one_smul]
  rw [h₂]
  rw [shear_axis he] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (heading_bound hb _ _) (by norm_num))

theorem empty_heading (hb : 0 < b) (hb' : b ≤ 1) (he : ‖e‖ = 1) :
    heading b 1 e = e := by
  have h : b ≤ ‖((1 : Op)†) e‖ := by rw [ContinuousLinearMap.adjoint_one]; exact he.symm ▸ hb'
  exact (heading_exact hb h).trans (empty_band he).2.1

section Continuous

variable {X : Type*} [TopologicalSpace X] {A : X → Op} {v : X → Plane}

theorem continuous_z (hb : 0 < b) (hA : Continuous A) (hv : Continuous v) :
    Continuous fun t => z b (A t) (v t) := by
  have hq : Continuous fun t => ((A t)†) (v t) :=
    (ContinuousLinearMap.adjoint.continuous.comp hA).clm_apply hv
  exact ((continuous_const.max (hq.norm.pow 2)).inv₀
    (fun t => (denom_pos hb (((A t)†) (v t))).ne')).smul hq

theorem continuous_heading (hb : 0 < b) (hA : Continuous A) (hv : Continuous v) :
    Continuous fun t => heading b (A t) (v t) := by
  have h := hA.clm_apply (continuous_z hb hA hv)
  simp only [heading, defect_apply]
  have hi : Continuous fun t => ⟪v t, A t (z b (A t) (v t))⟫ := hv.inner h
  exact hv.add (h.sub (hi.smul hv))

theorem continuous_shear (hb : 0 < b) (hA : Continuous A) (hv : Continuous v) :
    Continuous fun t => shear b (A t) (v t) := by
  have h := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Plane).continuous
  exact continuous_const.add
    ((h.comp ((innerSL ℝ).continuous.comp hv)).clm_apply ((continuous_heading hb hA hv).sub hv))

theorem continuous_row (hb : 0 < b) (hA : Continuous A) (hv : Continuous v)
    (he : ∀ t, ‖v t‖ = 1) :
    Continuous fun t => perp (shear b (A t) (v t)) (v t) :=
  continuous_perp (continuous_shear hb hA hv) hv fun t =>
    pull_ne_zero (shear_det (he t) _ _) (he t)

end Continuous
end Kirchhoff.Cascade.Clipping
