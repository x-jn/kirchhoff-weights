module

public import Damping.ArcsSegment

@[expose] public section

/-!
# Forward transfer in the physical coordinates

Only the reduced map is bounded in both time directions. The
contraction from exp(-d(t-s)) preserves the uniform forward bound
and changes the deviation from the identity by at most d(t-s).
-/

noncomputable section

namespace Damping.Arcs

open Set
open Kirchhoff.Cascade.PassiveTransfer (Op)

variable {H T k ρ t s d : ℝ} {c : ℝ → ℝ}

theorem damping_increment (hd : 0 ≤ d) (hs : s ≤ t) :
    Real.exp (-d*(t-s)) ≤ 1 ∧ |Real.exp (-d*(t-s)) - 1| ≤ d*(t-s) := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr hs)
  have he := Real.exp_le_one_iff.mpr hh
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  exact ⟨he,by linarith only [Real.add_one_le_exp (-d*(t-s))]⟩

theorem Tilt.forward (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hst : s ≤ t) (hd : 0 ≤ ρ*k) :
    ‖originalBetween k c ρ t s‖ ≤ 64 * factor H T ^ 2 := by
  rw [originalBetween,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (damping_increment hd hst).1).trans (h.segment hc ht hs ρ)

theorem Tilt.forward_increment (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hst : s ≤ t) (hd : 0 ≤ ρ*k) :
    ‖originalBetween k c ρ t s - 1‖ ≤
      (64 * (1+H) * factor H T ^ 2 + 1) * |ρ| * |t-s| := by
  let e := Real.exp (-(ρ*k)*(t-s))
  obtain ⟨he,hδ⟩ := damping_increment hd hst
  have hm : ‖originalBetween k c ρ t s - e • 1‖ ≤ ‖between k c ρ t s - 1‖ := by
    have eq : originalBetween k c ρ t s - e • 1 = e • (between k c ρ t s - 1) :=
      (smul_sub e (between k c ρ t s) (1:Op)).symm
    have en : ‖e‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact he
    exact (congrArg (fun A : Op => ‖A‖) eq).trans_le ((norm_smul e (between k c ρ t s - 1)).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) en))
  have hi : ‖e • (1:Op) - 1‖ ≤ |ρ| * |t-s| := by
    have hb : ρ*k ≤ |ρ| := by
      have hh := le_abs_self (ρ*k)
      rw [abs_mul] at hh
      exact hh.trans (mul_le_of_le_one_right (abs_nonneg _) h.tilt)
    have eq : e • (1:Op) - 1 = (e-1) • (1:Op) :=
      (congrArg (e • (1:Op) - ·) (one_smul ℝ (1:Op)).symm).trans
        (sub_smul e 1 (1:Op)).symm
    refine (congrArg (fun A : Op => ‖A‖) eq).trans_le ((norm_smul (e-1) (1:Op)).trans_le ?_)
    rw [Real.norm_eq_abs,norm_one,mul_one,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hδ.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hst))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (e • (1:Op)) _).trans
    ((add_le_add (hm.trans (h.segment_increment hc ht hs ρ)) hi).trans_eq (by ring))

end Damping.Arcs
