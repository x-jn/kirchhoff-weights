module

public import Unified.StageRows

@[expose] public section

/-!
# Old-weight allowance for packet jumps

The old part of a row is summed only up to the centre preceding
the new edge. The same smallness condition works for every choice
of the waits and for every subinterval of the old history.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Finset Filter Real

variable {a R α M I : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {W K n s t : ℕ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem Family.packet_jump_small (h : Family a 𝒰 𝒮 ℋ) (α M I : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop,
      2 * |(1+M)*I| * amplitude a α W * total a R (𝒰 R) (ℋ R) ≤ 1 := by
  have hs := h.total_tendsto.const_mul (2 * |(1+M)*I| * amplitude a α W)
  rw [mul_zero] at hs
  exact hs.eventually_le_const zero_lt_one

theorem Ready.old_weight (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (ht : t ≤ middle S H p n) :
    ∑ u ∈ Ico s t, weight a R α U S H p K n u ≤ amplitude a α W * total a R U H := by
  have hsub : Ico s t ⊆ range (middle S H p n) :=
    fun _ hu => mem_range.mpr ((mem_Ico.mp hu).2.trans_le ht)
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => (h.weight_pos ..).le)).trans ((h.sum_before hp n).trans ?_)
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (h.err_le _)
    (h.errpos _).le (amplitude_pos h.growth h.alpha W).le

theorem Ready.packet_jump (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (ht : t ≤ middle S H p n)
    (hx : 2 * |(1+M)*I| * amplitude a α W * total a R U H ≤ 1) :
    2 * ∑ u ∈ Ico s t, (1+M)*(I*weight a R α U S H p K n u) ≤ 1 := by
  simp only [← Finset.mul_sum,← mul_assoc]
  rw [mul_assoc 2 (1+M) I]
  rw [mul_assoc _ (amplitude ..)] at hx
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    (h.old_weight hp ht) (sum_nonneg (fun _ _ => (h.weight_pos ..).le)) (by positivity)) hx

end Kirchhoff.Unified.Stage
