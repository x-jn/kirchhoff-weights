module

public import Weights.PhaseChange
public import Weights.PhaseZeta

@[expose] public section

/-!
# The two estimates for differences of normalized passive solutions

The past estimate charges the whole earlier displacement once. The
future estimate charges the entire truncated band, and only the
weighted prefix up to the requested observation node outside it.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Finset

variable {T U : ℕ → Op} {g h w W : ℕ → ℝ} {e : Plane} {s t m : ℕ}
    {A B c C D F L : ℝ}

/-- Past propagation. If the band starts at the initial node, no
lower bound on the full divisor above one is used. -/
theorem past_stability (he : ‖e‖ = 1) (hst : s ≤ t)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hb' : ScaledBound (shift U s) h (t-s) B)
    (hp : Pull (shift T s) g (t-s) e c) (hq : Pull (shift U s) h (t-s) e c)
    (hw : ∀ j, 0 ≤ w j)
    (hband : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j)
    (hfar : ∀ j < s, ‖T j - U j‖ ≤ F * w j)
    (hA : 0 ≤ A) (hT : ProductBound T 0 s A) (hU : ProductBound U 0 s A)
    (hD : 0 < D) (hD₁ : 0 < s → D ≤ divisor g 0 (t-s)) (hD₂ : 0 < s → D ≤ divisor h 0 (t-s))
    (hL : 0 ≤ L) (h₀ : displacementCost B c C ≤ L)
    (h₁ : A * (displacementCost B c C * D⁻¹) ≤ L)
    (h₂ : (A^2*F) * (B/c * D⁻¹) ≤ L) (j : ℕ) (hj : j ≤ t) :
    ‖pastValue T s t e j - pastValue U s t e j‖ ≤ L * ∑ k ∈ range t, w k := by
  have hs := shift_change hband
  have hw' : 0 ≤ ∑ k ∈ Ico s t, w k := sum_nonneg fun k _ => hw k
  rw [← Nat.Ico_zero_eq_range]
  rcases le_or_gt s j with hsj|hsj
  · rw [past_inside hsj,past_inside hsj]
    exact (prepared_lipschitz he hg hh hB hc hb hb' hp hq hs
      (Nat.sub_le_sub_right hj s)).trans
      (mul_le_mul h₀ (sum_interval_le hw (Nat.zero_le _) le_rfl) hw' hL)
  · rw [past_outside hsj.le,past_outside hsj.le]
    have h₃ := hD₁ (Nat.zero_le j |>.trans_lt hsj)
    have h₄ := hD₂ (Nat.zero_le j |>.trans_lt hsj)
    have hX := prepared_displacement he hg hh hB hc hb hb' hp hq hs (Nat.zero_le _)
      hD (by simpa only [Nat.sub_zero] using h₃) (by simpa only [Nat.sub_zero] using h₄)
    have hY := prepared_initial hh hB hc hb' hq hD h₄
    have hT' := hT.interval (Nat.zero_le j) le_rfl
    have hU' := hU.interval (Nat.zero_le j) le_rfl
    have hP : ‖adjugate (travel T j s)‖ ≤ A := by
      rw [norm_adjugate]
      exact hT'.travel_le hsj.le
    have hPQ : ‖adjugate (travel T j s) - adjugate (travel U j s)‖ ≤
        A^2 * F * ∑ k ∈ Ico j s, w k := by
      rw [norm_adjugate_sub]
      exact travel_change hA hT' hU' (fun k _ hk => hfar k hk)
    refine (transported_change hw' (sum_nonneg fun k _ => hw k)
      hP hPQ hX hY h₁ h₂).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [add_comm,sum_Ico_consecutive w hsj.le hst]
    exact sum_interval_le hw (Nat.zero_le _) le_rfl

/-- Future propagation. The variable W will be the displacement
multiplied by the local time unit. The trajectory need only be given
up to the current terminal node m. -/
theorem future_stability (he : ‖e‖ = 1) (hst : s ≤ t)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (reverseOp T t) g (t-s) B)
    (hb' : ScaledBound (reverseOp U t) h (t-s) B)
    (hp : Pull (reverseOp T t) g (t-s) e c) (hq : Pull (reverseOp U t) h (t-s) e c)
    (hw : ∀ j, 0 ≤ w j) (hW : ∀ j, 0 ≤ W j)
    (hband : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j)
    (hfar : ∀ j, t ≤ j → j < m → ‖T j - U j‖ ≤ F * W j)
    (hA : 0 ≤ A) (hT : ProductBound T t m A) (hU : ProductBound U t m A)
    (hL : 0 ≤ L) (h₀ : displacementCost B c C ≤ L)
    (h₁ : A * displacementCost B c C ≤ L)
    (h₂ : (A^2*F) * (B/c) ≤ L) (j : ℕ) (hj : s ≤ j) (hm : j ≤ m) :
    ‖futureValue T s t e j - futureValue U s t e j‖ ≤
      L * ((∑ k ∈ Ico s t, w k) + ∑ k ∈ Ico s j, W k) := by
  have hs := reverse_change hband
  have hw' : 0 ≤ ∑ k ∈ Ico s t, w k := sum_nonneg fun k _ => hw k
  rcases le_or_gt j t with hjt|hjt
  · rw [future_inside hjt,future_inside hjt]
    exact (prepared_lipschitz he hg hh hB hc hb hb' hp hq hs
      (Nat.sub_le_sub_left hj t)).trans
      (mul_le_mul h₀ (le_add_of_nonneg_right (sum_nonneg fun k _ => hW k)) hw' hL)
  · rw [future_outside hjt.le,future_outside hjt.le]
    have hX := prepared_displacement he hg hh hB hc hb hb' hp hq hs (Nat.zero_le _)
      one_pos (divisor_prefix hg).1 (divisor_prefix hh).1
    have hY := prepared_initial hh hB hc hb' hq one_pos (divisor_prefix hh).1
    have hT' := hT.interval le_rfl hm
    have hU' := hU.interval le_rfl hm
    have hPQ := travel_change hA hT' hU' (w := W) (C := F)
      (fun k hk hk' => hfar k hk (hk'.trans_le hm))
    refine (transported_change hw' (sum_nonneg fun k _ => hW k)
      (hT'.travel_le hjt.le) hPQ hX hY (by simpa using h₁) (by simpa using h₂)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hL)
    exact sum_interval_le hW hst le_rfl

end Kirchhoff.Weights.Phase
