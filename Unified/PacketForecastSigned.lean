module

public import Unified.ForecastProduct

@[expose] public section

/-!
# Restoring a signed drag on a packet

The multiplier can grow on the part of a spectral ball off the
damping graph. We bound the accumulated exponent in absolute
value and pay this multiplier once, even for a subinterval
containing a change of mark.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade.Products
open Cascade.PassiveTransfer (Op Pair)
open Weights.Old Weights.Old.Period
open Damping.Transfer Finset


def price (M : ℝ) : ℝ := Real.exp 1 * multiplier M

theorem price_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ price M :=
  mul_nonneg (Real.exp_pos _).le (multiplier_nonneg hM)

private theorem rescale {C D x z : ℝ}
    (hC : 0 ≤ C) (hD : |D| ≤ 1) (hx : 0 ≤ x)
    (hf : x ≤ C*z) (hb : z ≤ C*x) :
    Real.exp D*x ≤ Real.exp 1*C*z ∧ z ≤ Real.exp 1*C*(Real.exp D*x) := by
  constructor
  · rw [mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (le_of_abs_le hD)) hf hx (Real.exp_pos _).le
  · refine hb.trans ?_
    rw [show Real.exp 1*C*(Real.exp D*x) = (Real.exp 1*Real.exp D)*(C*x) by ring,
      ← Real.exp_add]
    exact le_mul_of_one_le_left (mul_nonneg hC hx)
      (Real.one_le_exp (by linarith only [(abs_le.mp hD).1]))

theorem signed_restore {C : ℝ} {d : ℕ → ℝ} {T : ℕ → Op} {s t : ℕ}
    (hst : s ≤ t) (hd : ∑ j ∈ Ico s t, |d j| ≤ 1)
    (h : Controlled C (segment T s (t-s))) :
    Controlled (Real.exp 1*C) (segment (withLoss T d) s (t-s)) := by
  have he : |logScale d s t| ≤ 1 := by
    have hh := (abs_sum_le_sum_abs d (Ico s t)).trans hd
    rw [sum_Ico_eq_sub d hst,abs_sub_comm] at hh
    exact hh
  have hf (z : Pair) := rescale h.nonneg he (norm_nonneg _) (h.forward z) (h.backward z)
  have hb (z : Pair) := rescale h.nonneg he (length_nonneg _)
    (h.euclideanForward z) (h.euclideanBackward z)
  refine ⟨mul_nonneg (Real.exp_pos _).le h.nonneg,?_,?_,?_,?_⟩
  · intro z
    rw [restore,Nat.add_sub_of_le hst,scaled_norm]
    exact (hf z).1
  · intro z
    rw [restore,Nat.add_sub_of_le hst,scaled_norm]
    exact (hf z).2
  · intro z
    rw [restore,Nat.add_sub_of_le hst,length_smul,abs_of_pos scale_pos]
    exact (hb z).1
  · intro z
    rw [restore,Nat.add_sub_of_le hst,length_smul,abs_of_pos scale_pos]
    exact (hb z).2

theorem cost_bound {A : ℕ → Period} {s t : ℕ} {ρ k M r : ℝ}
    (hM : 1 ≤ M) (hd : |ρ*k| ≤ r)
    (ha : ∀ u, s ≤ u → u < t → Valid M (A u))
    (hn : (t:ℝ)*(r*M) ≤ 1) :
    ∑ j ∈ Ico s t, |ρ*k*(A j).duration| ≤ 1 := by
  have hr := (abs_nonneg _).trans hd
  have hm := zero_le_one.trans hM
  calc
    _ ≤ ∑ _j ∈ Ico s t, r*M := by
      refine sum_le_sum ?_
      intro j hj
      have h := (ha j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).1
      rw [abs_mul,abs_of_pos (h.pos hM)]
      exact mul_le_mul hd h.2 (h.pos hM).le hr
    _ = ((t-s:ℕ):ℝ)*(r*M) := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le t s))
      (mul_nonneg hr hm)).trans hn

end Kirchhoff.Unified.Forecast.Packet
