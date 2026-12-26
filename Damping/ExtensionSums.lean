module

public import Damping.GrowthNodes

@[expose] public section

/-!
# Summation on one appended edge

Each cut has a single flight crossing to the adjacent cut. The flight is
one of the two steps at distance zero. The passive tail estimate trades
the number of steps against the frequency of each affected label.
-/

noncomputable section
namespace Damping.Extension

open Damping.Waits Finset Real

/-- The two cuts have indices c and c+1 in chronological numbering. -/
def cutDistance (c s : ℕ) := if s ≤ c then c - s else s - (c + 1)

/-- Each distance occurs at most twice on an arbitrary collection of
nodes. This includes distance zero when both cuts are present. -/
theorem cut_count (F : Finset ℕ) (c j : ℕ) :
    (F.filter (fun s => cutDistance c s = j)).card ≤ 2 := by
  have h : F.filter (fun s => cutDistance c s = j) ⊆ ({c-j, c+1+j} : Finset ℕ) := by
    intro s hs
    have hj := (mem_filter.mp hs).2
    simp only [mem_insert, mem_singleton]
    unfold cutDistance at hj
    split at hj <;> omega
  exact (card_le_card h).trans
    ((card_insert_le _ _).trans (by simp))

/-- Uniform exponential tail cost, independent of both half-stay lengths. -/
theorem cut_exp_sum (F : Finset ℕ) (c : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∑ s ∈ F, Real.exp (-μ * (cutDistance c s : ℝ)) ≤
      2 * (1 - Real.exp (-μ))⁻¹ := by
  have he : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)
  have hsum := summable_geometric_of_lt_one (Real.exp_pos _).le he
  have hw (j : ℕ) : 0 ≤ Real.exp (-μ) ^ j := pow_nonneg (Real.exp_pos _).le _
  have hcard (j : ℕ) :
      ((F.filter (fun s => cutDistance c s = j)).card : ℝ) ≤ 2 * (fun _ : ℕ => (1:ℝ)) (j+1) := by
    simp only [mul_one]
    exact_mod_cast cut_count F c j
  have hn := node_sum_le_finset (H := fun _ => 1) (w := fun j => Real.exp (-μ) ^ j)
    (C := 2) (J := cutDistance c) hcard hw (by simpa only [one_mul] using hsum)
  simp only [one_mul, tsum_geometric_of_lt_one (Real.exp_pos _).le he] at hn
  simp_rw [mul_comm (-μ), Real.exp_natCast_mul]
  exact hn

/-- Comparison for all passive labels l ≥ j-K-2. -/
theorem long_wait_le_label {H : ℕ → ℝ} {R a : ℝ} {K j l : ℕ}
    (hR : 0 ≤ R) (ha : 1 ≤ a) (hh : H (j+1) ≤ freq R a (j+1))
    (hl : j - K - 2 ≤ l) :
    H (j+1) ≤ a^(K+3) * freq R a l := by
  calc
    _ ≤ freq R a (j+1) := hh
    _ ≤ freq R a (l+(K+3)) := freq_mono hR ha (by omega)
    _ = _ := by rw [freq_add, mul_comm]

/-- Uniform cost of the recent passive labels in the loss comparison.
The comparison hratio is only needed on the labels that are present. -/
theorem passive_loss_sum {F : Finset ℕ} {L ε : ℕ → ℝ} {m N : ℕ}
    {A B C H L₀ q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hL : ∀ l ∈ F, 0 ≤ L l) (hL0 : 0 < L₀) (hscale : L₀⁻¹ ≤ q)
    (hcount : ((N-m : ℕ) : ℝ) ≤ C * H)
    (hratio : ∀ l ∈ F, H ≤ B * L l) :
    (∑ _ ∈ Ico m N, A * L₀⁻¹ * ∑ l ∈ F, L l * ε l ^ 2) ≤
      q * (A * C * B * ∑ l ∈ F, L l ^ 2 * ε l ^ 2) := by
  have hsum : 0 ≤ ∑ l ∈ F, L l * ε l ^ 2 :=
    sum_nonneg fun l hl => mul_nonneg (hL l hl) (sq_nonneg _)
  have hbound : H * (∑ l ∈ F, L l * ε l ^ 2) ≤ B * ∑ l ∈ F, L l ^ 2 * ε l ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun l hl => ?_
    refine (mul_le_mul_of_nonneg_right (hratio l hl) (mul_nonneg (hL l hl) (sq_nonneg _))).trans_eq ?_
    ring
  have hsum' : 0 ≤ ∑ l ∈ F, L l ^ 2 * ε l ^ 2 :=
    sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  calc
    _ ≤ C * H * (A * L₀⁻¹ * ∑ l ∈ F, L l * ε l ^ 2) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (mul_nonneg hA (inv_nonneg.mpr hL0.le)) hsum)
    _ = L₀⁻¹ * (A * C * (H * ∑ l ∈ F, L l * ε l ^ 2)) := by ring
    _ ≤ L₀⁻¹ * (A * C * (B * ∑ l ∈ F, L l ^ 2 * ε l ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (mul_nonneg hA hC))
        (inv_nonneg.mpr hL0.le)
    _ ≤ _ := by
      rw [← mul_assoc (A*C)]
      exact mul_le_mul_of_nonneg_right hscale
        (mul_nonneg (mul_nonneg (mul_nonneg hA hC) hB) hsum')

end Damping.Extension


