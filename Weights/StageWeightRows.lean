module

public import Weights.StageWeightLocal

@[expose] public section

/-!
# Summable cost of all one-edge changes

The estimate is pointwise in the edge number.  The dominating sequence
does not depend on any previously selected waiting counts.  In particular
the maximum can be taken separately for each edge before summation.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real Filter Finset
open scoped Topology

def row (a R α : ℝ) (K : ℕ) (L : ℕ → ℕ) (M : ℕ) : ℝ :=
  ∑ s ∈ range (mark L (M+1) + 1), weight a R α K L M s

def amplitude (a α : ℝ) : ℝ := a * (1 - exp (-α / 2))⁻¹ + 31

def majorant (a R α : ℝ) (H : ℕ → ℝ) (M : ℕ) : ℝ :=
  amplitude a α * cost a R H (M/4)

variable {a R α : ℝ} {H : ℕ → ℝ} {L : ℕ → ℕ} {K M s : ℕ}

theorem amplitude_pos (ha : 1 < a) (hα : 0 < α) : 0 < amplitude a α := by
  have h0 := zero_lt_one.trans ha
  have hr : 0 < 1 - exp (-α / 2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold amplitude
  positivity

namespace Waits

theorem majorant_nonneg (h : Waits a R H) (hα : 0 < α) (M : ℕ) :
    0 ≤ majorant a R α H M :=
  mul_nonneg (amplitude_pos h.growth hα).le (h.cost_nonneg _)

theorem majorant_partial (h : Waits a R H) (hα : 0 < α) (n : ℕ) :
    ∑ M ∈ range n, majorant a R α H M ≤ 4 * amplitude a α * total a R H := by
  unfold majorant
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_blocks_le h.cost_summable h.cost_nonneg n)
    (amplitude_pos h.growth hα).le).trans_eq (by unfold total; ring)

theorem majorant_summable (h : Waits a R H) (hα : 0 < α) :
    Summable (majorant a R α H) :=
  summable_of_sum_range_le (h.majorant_nonneg hα) (h.majorant_partial hα)

theorem majorant_total (h : Waits a R H) (hα : 0 < α) :
    ∑' M, majorant a R α H M ≤ 4 * amplitude a α * total a R H :=
  (h.majorant_summable hα).tsum_le_of_sum_range_le (h.majorant_partial hα)

end Waits

namespace Clock

theorem row_nonneg (h : Clock a R H L) (α : ℝ) (K M : ℕ) : 0 ≤ row a R α K L M :=
  sum_nonneg fun _ _ => (h.weight_pos ..).le

theorem weight_le_row (h : Clock a R H L) (α : ℝ) (K : ℕ)
    (hs : s ≤ mark L (M+1)) : weight a R α K L M s ≤ row a R α K L M :=
  single_le_sum (f := weight a R α K L M) (fun _ _ => (h.weight_pos ..).le)
    (mem_range.mpr (Nat.lt_succ_of_le hs))

/-- The exponential part before the new middle sums to O(1/λⱼ). -/
theorem sum_before (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K) (M : ℕ) :
    ∑ s ∈ range (mark L M), tail a R α L M s ≤
      a * (1 - exp (-α / 2))⁻¹ * varrho a R (M/4) := by
  let r := exp (-α / 2)
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hr0 hr
  have hgeo := hg.summable.sum_le_tsum (range (mark L M))
    (fun i _ => pow_nonneg hr0 i)
  rw [hg.tsum_eq] at hgeo
  have hmark : tail a R α L M (mark L M) = varrho a R (M/4) := by
    rw [tail, h.gen_mark, fade_eq_one le_rfl, mul_one]
  calc
    _ ≤ ∑ s ∈ range (mark L M),
        a * varrho a R (M/4) * r ^ (mark L M - 1 - s) := by
      refine sum_le_sum fun s hs => ?_
      have ht := h.tail_damped hα hL (mem_range.mp hs).le le_rfl
      rw [hmark, mul_right_comm] at ht
      refine ht.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg h.waits.a_pos.le (h.waits.varrho_pos _).le))
      exact pow_le_pow_of_le_one hr0 hr.le (by omega)
    _ = a * varrho a R (M/4) * ∑ s ∈ range (mark L M), r ^ s := by
      rw [← Finset.mul_sum, sum_range_reflect (fun j => r ^ j)]
    _ ≤ a * varrho a R (M/4) * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left hgeo
        (mul_nonneg h.waits.a_pos.le (h.waits.varrho_pos _).le)
    _ = _ := by rw [mul_right_comm]

/-- Only the new edge has no exponential localization. The successor of
the current generation covers its last incoming long half-stay. -/
theorem sum_after (h : Clock a R H L) (hα : 0 < α) (M : ℕ) :
    ∑ i ∈ range (L M + 1), tail a R α L M (mark L M + i) ≤
      7 * cost a R H (M/4) := by
  calc
    _ ≤ ∑ _ ∈ range (L M + 1), varrho a R (M/4) := by
      refine sum_le_sum fun i _ => (h.tail_le hα M _).trans (h.waits.varrho_anti ?_)
      rw [← h.gen_mark M]
      exact h.gen_mono (Nat.le_add_right _ _)
    _ = ((L M : ℝ) + 1) * varrho a R (M/4) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      rw [cost, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (h.waits.varrho_pos _).le
      linarith only [h.upper M, h.waits.one_le_H (M/4+1)]

/-- The floor times the number of older nodes is bounded using the already
summed time budget. This avoids a second geometric series over generations. -/
theorem sum_floor (h : Clock a R H L) (hL : Large a R α K) (hD : total a R H ≤ 1)
    (M : ℕ) :
    ∑ _ ∈ range (mark L (M+1) + 1), delta a R α K M ≤ 24 * cost a R H (M/4) := by
  calc
    _ ≤ ∑ s ∈ range (mark L (M+1) + 1), varrho a R (gen L s) * varrho a R (M/4) := by
      refine sum_le_sum fun s hs => (h.waits.delta_square hL M).trans ?_
      rw [sq]
      exact mul_le_mul (h.waits.varrho_anti (h.gen_until (Nat.le_of_lt_succ (mem_range.mp hs))))
        (h.waits.varrho_anti (Nat.le_succ _)) (h.waits.varrho_pos _).le
        (h.waits.varrho_pos _).le
    _ ≤ (24 * total a R H) * varrho a R (M/4) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.sum_varrho _) (h.waits.varrho_pos _).le
    _ ≤ _ := mul_le_mul (by linarith) (h.waits.varrho_le_cost _)
      (h.waits.varrho_pos _).le (by norm_num)

/-- The majorant depends only on the unrounded schedule. -/
theorem row_le (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hD : total a R H ≤ 1) (M : ℕ) : row a R α K L M ≤ majorant a R α H M := by
  have hp := (h.sum_before hα hL M).trans
    (mul_le_mul_of_nonneg_left (h.waits.varrho_le_cost _)
      (mul_nonneg h.waits.a_pos.le (inv_nonneg.mpr (sub_nonneg.mpr
        (exp_le_one_iff.mpr (by linarith))))))
  have hs : ∑ s ∈ range (mark L (M+1) + 1), tail a R α L M s ≤
      a * (1 - exp (-α / 2))⁻¹ * cost a R H (M/4) + 7 * cost a R H (M/4) := by
    rw [mark_succ, Nat.add_assoc, sum_range_add]
    exact add_le_add hp (h.sum_after hα M)
  rw [row, show (fun s => weight a R α K L M s) =
      (fun s => tail a R α L M s + delta a R α K M) from rfl, sum_add_distrib]
  exact (add_le_add hs (h.sum_floor hL hD M)).trans_eq (by unfold majorant amplitude; ring)

theorem row_summable (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hD : total a R H ≤ 1) : Summable (row a R α K L) :=
  Summable.of_nonneg_of_le (h.row_nonneg _ _) (h.row_le hα hL hD)
    (h.waits.majorant_summable hα)

theorem row_total (h : Clock a R H L) (hα : 0 < α) (hL : Large a R α K)
    (hD : total a R H ≤ 1) :
    ∑' M, row a R α K L M ≤ 4 * amplitude a α * total a R H :=
  ((h.row_summable hα hL hD).tsum_le_tsum (h.row_le hα hL hD)
    (h.waits.majorant_summable hα)).trans (h.waits.majorant_total hα)

end Clock

end Kirchhoff.Weights.StageWeight

