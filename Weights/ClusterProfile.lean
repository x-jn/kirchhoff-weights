module

public import Weights.ClusterBoxSum

@[expose] public section

/-!
# Summability of the model discrepancy on the new edge

The first cut is the flight's initial node and the second cut is its
successor. The profile vanishes on the earlier part of the path. Its
sum is uniformly bounded, independently of the two waiting times.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Finset Real

def profile (μ : ℝ) (start cut i : ℕ) : ℝ :=
  if i < start then 0 else
    if i ≤ cut then exp (-μ * ((cut-i : ℕ) : ℝ)) else
      exp (-μ * ((i-(cut+1) : ℕ) : ℝ))

theorem profile_nonneg (μ : ℝ) (start cut i : ℕ) :
    0 ≤ profile μ start cut i := by unfold profile; split_ifs <;> positivity

theorem profile_before (μ : ℝ) {start cut i : ℕ} (hi : i < start) :
    profile μ start cut i = 0 := ite_eq_left hi

theorem profile_cost_uniform {μ : ℝ} (hμ : 0 < μ) (start cut n : ℕ) :
    cost n (profile μ start cut) ≤ 2 * (1 - exp (-μ))⁻¹ := by
  let q := exp (-μ)
  have hq : 0 ≤ q := (exp_pos _).le
  have hlt : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have hsum (N : ℕ) : ∑ i ∈ range N, q ^ i ≤ (1-q)⁻¹ := by
    have hg := hasSum_geometric_of_lt_one hq hlt
    exact (hg.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq i)).trans_eq hg.tsum_eq
  have hexp (i : ℕ) : exp (-μ * (i:ℝ)) = q^i := by
    rw [mul_comm, Real.exp_natCast_mul]
  have hleft : ∑ i ∈ range (cut+1), profile μ start cut i ≤ (1-q)⁻¹ := by
    calc
      _ ≤ ∑ i ∈ range (cut+1), q ^ (cut+1-1-i) := by
        apply sum_le_sum
        intro i hi
        have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [profile, ite_eq_left h, Nat.add_sub_cancel, hexp]
        split
        · exact pow_nonneg hq _
        exact le_rfl
      _ = ∑ i ∈ range (cut+1), q ^ i := sum_range_reflect (fun i => q ^ i) _
      _ ≤ _ := hsum _
  have hright : ∑ i ∈ range n, profile μ start cut (cut+1+i) ≤ (1-q)⁻¹ := by
    refine le_trans ?_ (hsum n)
    apply sum_le_sum
    intro i _
    rw [profile, ite_eq_right (show ¬ cut+1+i ≤ cut by omega),
      Nat.add_sub_cancel_left, hexp]
    split
    · exact pow_nonneg hq _
    exact le_rfl
  calc
    _ ≤ ∑ i ∈ range (cut+1+n), profile μ start cut i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => profile_nonneg ..)
    _ ≤ _ := by
      rw [sum_range_add, two_mul]
      exact add_le_add hleft hright

end Kirchhoff.Weights.Cluster
