module

public import Damping.ArcsTransmission

@[expose] public section

/-!
# Transfer between any two times of one arc

The reduced system has determinant one. Its inverse is the planar
adjugate, with the two fixed norm conversions accounting for at most
a factor four. The same estimates therefore hold backwards and do not
require a lower bound on the damping exponential.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff.Cascade
open Kirchhoff.Cascade.PassiveTransfer (Op)
open Kirchhoff.Cascade.Directions (ofPairOp asPair adjugate)

def back (P : Op) : Op := ofPairOp.symm (adjugate (ofPairOp P))

theorem back.det (P : Op) : (back P).det = P.det := by
  rw [← Directions.ofPairOp_det,back,ofPairOp.apply_symm_apply,
    Directions.det_adjugate,Directions.ofPairOp_det]

theorem back.left {P : Op} (hd : P.det = 1) : back P * P = 1 := by
  apply ofPairOp.injective
  rw [map_mul,map_one]
  change ofPairOp (back P) * ofPairOp P = 1
  rw [back,ofPairOp.apply_symm_apply]
  exact Directions.adjugate_mul ((Directions.ofPairOp_det P).trans hd)

theorem back.right {P : Op} (hd : P.det = 1) : P * back P = 1 := by
  apply ofPairOp.injective
  rw [map_mul,map_one]
  change ofPairOp P * ofPairOp (back P) = 1
  rw [back,ofPairOp.apply_symm_apply]
  exact Directions.mul_adjugate ((Directions.ofPairOp_det P).trans hd)

theorem back.bound (P : Op) : ‖back P‖ ≤ 4 * ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have he : back P z = asPair ((adjugate (ofPairOp P)) (asPair.symm z)) := rfl
  rw [he]
  refine (Directions.asPair_bound _).trans (((adjugate (ofPairOp P)).le_opNorm _).trans ?_)
  rw [Directions.norm_adjugate]
  exact (mul_le_mul (Directions.ofPairOp_bound P) (Directions.asPair_symm_bound z)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

def between (k : ℝ) (c : ℝ → ℝ) (ρ t s : ℝ) : Op :=
  Rop k c ρ t * back (Rop k c ρ s)

variable {H T k ρ t s u d : ℝ} {c x v : ℝ → ℝ}

theorem between.det (hc : Continuous c) (ht : 0 ≤ t) (hs : 0 ≤ s) (k ρ : ℝ) :
    (between k c ρ t s).det = 1 := by
  have he : ∀ P Q : Op, (P * Q).det = P.det * Q.det := fun P Q =>
    LinearMap.det_comp P.toLinearMap Q.toLinearMap
  rw [between,he,back.det,Rop.det hc ht,Rop.det hc hs,one_mul]

theorem between.self (hc : Continuous c) (ht : 0 ≤ t) (k ρ : ℝ) :
    between k c ρ t t = 1 :=
  back.right (Rop.det hc ht _ _)

theorem between.join (hc : Continuous c) (hs : 0 ≤ s) (k ρ t u : ℝ) :
    between k c ρ t s * between k c ρ s u = between k c ρ t u := by
  rw [between,between,between,← mul_assoc,mul_assoc (Rop k c ρ t),
    back.left (Rop.det hc hs ρ k),mul_one]

theorem between.apply (hc : Continuous c) (hs : 0 ≤ s) (k ρ t : ℝ) :
    between k c ρ t s * Rop k c ρ s = Rop k c ρ t := by
  rw [between,mul_assoc,back.left (Rop.det hc hs ρ k),mul_one]

theorem Tilt.segment (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ρ : ℝ) :
    ‖between k c ρ t s‖ ≤ 64 * factor H T ^ 2 := by
  have hf := factor_nonneg h.base.pos.le T
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (h.transfer hc ht ρ) ((back.bound _).trans
    (mul_le_mul_of_nonneg_left (h.transfer hc hs ρ) (by norm_num : (0:ℝ) ≤ 4)))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Tilt.segment_increment (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ρ : ℝ) :
    ‖between k c ρ t s - 1‖ ≤ 64 * (1+H) * factor H T ^ 2 * |ρ| * |t-s| := by
  have hf := factor_nonneg h.base.pos.le T
  have hH := h.base.pos
  have he : between k c ρ t s - 1 =
      (Rop k c ρ t - Rop k c ρ s) * back (Rop k c ρ s) := by
    rw [sub_mul,back.right (Rop.det hc hs.1 ρ k),between]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (h.transfer_increment hc ht hs ρ) ((back.bound _).trans
    (mul_le_mul_of_nonneg_left (h.transfer hc hs ρ) (by norm_num : (0:ℝ) ≤ 4)))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

def originalBetween (k : ℝ) (c : ℝ → ℝ) (ρ t s : ℝ) : Op :=
  Real.exp (-(ρ*k)*(t-s)) • between k c ρ t s

theorem originalBetween.apply (hc : Continuous c) (hs : 0 ≤ s) (k ρ t : ℝ) :
    originalBetween k c ρ t s * Oop k c ρ s = Oop k c ρ t := by
  rw [originalBetween,Oop,Oop,smul_mul_assoc,mul_smul_comm,
    between.apply hc hs,smul_smul,← Real.exp_add]
  rw [show -(ρ*k)*(t-s) + -(ρ*k)*s = -(ρ*k)*t by ring]

theorem Damped.transmit_between (h : Damped T ρ d c x v) (hc : Continuous c)
    (hd : d = ρ*k) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    (x t,v t) = originalBetween k c ρ t s (x s,v s) := by
  rw [h.identify hc hd ht,h.identify hc hd hs,← originalBetween.apply hc hs.1 k ρ t]
  rfl

end Damping.Arcs
