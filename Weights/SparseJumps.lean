module

public import Weights.WaitStairs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A monotone weight with sparse jumps

At the k-th threshold the new step contributes exactly $2^{-k}$ to the
integral test. The jump there has size $(\log 2)x/\log x$.
-/

noncomputable section
namespace Kirchhoff.Weights.SparseJumps

open Filter Set MeasureTheory

def threshold (k : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ k : ℕ)

def weight (x : ℝ) : ℝ :=
  ∑' k : ℕ, if threshold k ≤ x then threshold k / (2 : ℝ)^k else 0

theorem one_le_threshold (k : ℕ) : 1 ≤ threshold k :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem threshold_pos (k : ℕ) : 0 < threshold k :=
  zero_lt_one.trans_le (one_le_threshold k)

theorem threshold_atTop : Tendsto threshold atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))

theorem summable_terms (x : ℝ) :
    Summable (fun k : ℕ => if threshold k ≤ x then threshold k / (2 : ℝ)^k else 0) := by
  simpa only [indicator, mem_Ici] using
    Examples.stair_summable threshold_atTop (fun k => threshold k / (2 : ℝ)^k) x

private theorem term_nonneg (x : ℝ) (k : ℕ) :
    0 ≤ if threshold k ≤ x then threshold k / (2 : ℝ)^k else 0 := by
  split
  · exact div_nonneg (threshold_pos k).le (by positivity)
  · exact le_rfl

theorem nonneg (x : ℝ) : 0 ≤ weight x :=
  tsum_nonneg (term_nonneg x)

theorem monotone : Monotone weight := by
  intro x y hxy
  refine (summable_terms x).tsum_le_tsum ?_ (summable_terms y)
  intro k
  by_cases h : threshold k ≤ x
  · rw [ite_eq_left h, ite_eq_left (h.trans hxy)]
  · rw [ite_eq_right h]
    exact term_nonneg y k

theorem jump (k : ℕ) : threshold k / (2 : ℝ)^k ≤ weight (threshold k) := by
  have hj := (summable_terms (threshold k)).le_tsum k (fun i _ => term_nonneg _ i)
  rw [ite_eq_left (le_refl _)] at hj
  exact hj

theorem integral_eq_two :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (weight x / x^2)) = 2 := by
  have he : weight = Examples.stair threshold (fun k => threshold k / (2 : ℝ)^k) := by
    funext x
    simp only [weight, Examples.stair, indicator, mem_Ici]
  rw [he, Examples.stair_integral threshold_atTop one_le_threshold
    (fun j => div_nonneg (threshold_pos j).le (by positivity))]
  calc
    _ = ∑' k : ℕ, ENNReal.ofReal (((1 : ℝ) / 2)^k) := by
      refine tsum_congr fun k => ?_
      rw [div_right_comm, div_self (threshold_pos k).ne', div_pow, one_pow]
    _ = 2 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two,
        tsum_geometric_two]
      norm_num

end Kirchhoff.Weights.SparseJumps
