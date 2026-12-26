module

public import Kirchhoff.Gevrey.MovingSpectrum

@[expose] public section

/-!
# Signed multipliers and exact moving model identities

All identities act on the Euclidean plane in the original real coordinates.
The signed root is the same for the two travel directions. The elliptic
identity with adjugates reverses a half indexed outwards from its cut.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions

variable {U W V : Op}

theorem root_hyp (h : 2 < |Elliptic.tr W|) :
    1 < |root W| ∧ root W + (root W)⁻¹ = Elliptic.tr W := by
  let t := Elliptic.tr W
  change 2 < |t| at h
  have ht : 0 ≤ t^2 - 4 := by nlinarith [sq_abs t]
  have hx := Real.sq_sqrt ht
  have hp := Real.sqrt_nonneg (t^2 - 4)
  have hm : ((t - Real.sqrt (t^2-4)) / 2) * ((t + Real.sqrt (t^2-4)) / 2) = 1 := by
    nlinarith
  rcases lt_abs.mp h with hx' | hx'
  · have hr : root W = (t + Real.sqrt (t^2-4)) / 2 := by
      simp only [t, root, show 2 < Elliptic.tr W from hx', ite_true]
    rw [hr, ← eq_inv_of_mul_eq_one_left hm]
    exact ⟨by linarith [le_abs_self ((t + Real.sqrt (t^2-4))/2)],
      by change _ = t; ring⟩
  · have hn : t < -2 := by linarith
    have hr : root W = (t - Real.sqrt (t^2-4)) / 2 := by
      simp only [t, root, show ¬2 < Elliptic.tr W from show ¬2 < t by linarith,
        show Elliptic.tr W < -2 from hn, ite_false, ite_true]
    rw [hr, ← eq_inv_of_mul_eq_one_right hm]
    exact ⟨by linarith [neg_le_abs ((t - Real.sqrt (t^2-4))/2)],
      by change _ = t; ring⟩

theorem root_one (h : |Elliptic.tr W| ≤ 2) : root W = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  simp only [root, ite_eq_right h₂.not_gt, ite_eq_right h₁.not_gt]

theorem root_ge (W : Op) : 1 ≤ |root W| := by
  rcases le_or_gt |Elliptic.tr W| 2 with h | h
  · rw [root_one h, abs_one]
  · exact (root_hyp h).1.le

theorem root_ne_zero (W : Op) : root W ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (root_ge W))

theorem root_adj (hw : W.det = 1) : root (adjugate W) = root W := by
  simp only [root, HalfStay.tr_adj hw]

theorem angle_adj (hw : W.det = 1) : Elliptic.angle (adjugate W) = Elliptic.angle W := by
  rw [Elliptic.angle, Elliptic.angle, HalfStay.tr_adj hw]

theorem root_limit {d : HalfStay.Data} (h : HalfStay.Valid d) :
    root d.target = d.limit.b := by
  by_cases hh : d.hyper
  · have hu : 2 < |Elliptic.tr d.target| := by rw [h.target_trace]; exact hh
    have ht := h.fits.hyp hh
    exact HalfStay.multiplier_unique (root_hyp hu).1 ht.large
      ((root_hyp hu).2.trans (h.target_trace.trans ht.trace.symm))
  · rw [(h.fits.ell hh).1, root_one]
    rw [h.target_trace]
    exact (h.elliptic hh).elliptic.le

theorem angle_target {d : HalfStay.Data} (h : HalfStay.Valid d) :
    Elliptic.angle d.target = Elliptic.angle d.U := by
  rw [Elliptic.angle, Elliptic.angle, h.target_trace]

theorem adj_add (W V : Op) :
    adjugate (W + V) = adjugate W + adjugate V := by
  apply sub_eq_iff_eq_add.mp
  rw [← adjugate_sub, add_sub_cancel_right]

theorem turn_adj (h : Elliptic.Hyp U) (t : ℝ) :
    adjugate (Elliptic.turn (Elliptic.J (adjugate U)) t) =
      Elliptic.turn (Elliptic.J U) t := by
  have hdet : U.det = 1 := h.det
  simp only [Elliptic.turn, Elliptic.J, angle_adj hdet, adj_add, adjugate_smul, adjugate_sub,
    adjugate_one, adjugate_adjugate]

theorem root_sign (h : 2 < |Elliptic.tr W|) : 0 < root W ↔ 0 < Elliptic.tr W := by
  have ht := (root_hyp h).2
  rw [← ht]
  constructor
  · intro hpos
    exact add_pos hpos (inv_pos.mpr hpos)
  · intro hpos
    by_contra! hn
    exact hpos.not_ge (add_nonpos hn (inv_nonpos.mpr hn))

theorem proj_properties (h : 2 < |Elliptic.tr W|) (hd : W.det = 1) :
    proj W * proj W = proj W ∧ proj W ≠ 0 ∧ proj W ≠ 1 ∧
    split W ((root W)⁻¹ ^ 2) = (root W)⁻¹ • W := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Products.expanding_properties finrank_euclideanSpace_fin hd
    (root_hyp h).1 (root_hyp h).2
  exact ⟨h₁,h₂,h₃,h₄.symm⟩

theorem split_mul (h : 2 < |Elliptic.tr W|) (hd : W.det = 1) (t s : ℝ) :
    split W t * split W s = split W (t*s) := by
  have hp := (proj_properties h hd).1
  have hps : proj W * (1-proj W) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hsp : (1-proj W) * proj W = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hss : (1-proj W) * (1-proj W) = 1-proj W := by
    rw [mul_sub, mul_one, hsp, sub_zero]
  have left_smul (a : ℝ) (P Q : Op) : (a • P) * Q = a • (P * Q) := rfl
  have right_smul (a : ℝ) (P Q : Op) : P * (a • Q) = a • (P * Q) :=
    ContinuousLinearMap.ext fun x => map_smul P a (Q x)
  have smul0 (a : ℝ) : a • (0 : Op) = 0 := by
    ext x i
    simp
  have smulsmul (a b : ℝ) (P : Op) : a • (b • P) = (a*b) • P :=
    ContinuousLinearMap.ext fun x => smul_smul a b (P x)
  rw [split, split, split, add_mul, mul_add, mul_add, hp, right_smul, hps, smul0,
    left_smul, hsp, smul0, left_smul, right_smul, hss, smulsmul,
    add_zero, zero_add]

end Kirchhoff.Gevrey.MovingSpectrum
