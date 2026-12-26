module

public import Damping.GrowthConsequences

@[expose] public section

/-!
# Counting nodes by generation

Each middle belongs to the edge leaving it. Hence the number of starting
nodes for the steps of edge `m` is exactly `n⁺ m + 1 + n⁻ (m+1)`. This
keeps the incoming half of the next long stay in the count, without any
ratio hypothesis on the long waits.
-/

noncomputable section

namespace Damping.Waits

open Filter Finset
open scoped Topology

variable {N : ℕ} {J : ℕ → ℕ} {H w : ℕ → ℝ} {C : ℝ}

/-- Group an arbitrary finite set of nodes by generation. -/
theorem node_sum_le_finset {F : Finset ℕ}
    (hcount : ∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => H (j + 1) * w j)) :
    (∑ s ∈ F, w (J s)) ≤ C * ∑' j, H (j + 1) * w j := by
  have hm : ∀ s ∈ F, J s ∈ F.image J := fun _ h => mem_image_of_mem J h
  have hn (j : ℕ) : 0 ≤ C * (H (j + 1) * w j) := by
    rw [← mul_assoc]
    exact mul_nonneg ((Nat.cast_nonneg _).trans (hcount j)) (hw _)
  rw [← sum_fiberwise_of_maps_to' hm w, ← hs.tsum_mul_left C]
  apply le_trans _ ((hs.mul_left C).sum_le_tsum (F.image J) (fun j _ => hn j))
  refine sum_le_sum fun j _ => ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcount j) (hw _)

/-- The bound for every finite prefix is independent of the stopping
node. Specializing to `w = err U R a` gives the bound in [P] (sumrho). -/
theorem node_sum_le
    (hcount : ∀ j, (((Finset.range N).filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => H (j + 1) * w j)) :
    (∑ s ∈ Finset.range N, w (J s)) ≤ C * ∑' j, H (j + 1) * w j :=
  node_sum_le_finset hcount hw hs

/-- Passing to all nodes, including convergence of the series. -/
theorem node_series
    (hcount : ∀ (N j : ℕ), (((range N).filter (fun s => J s = j)).card : ℝ) ≤ C * H (j + 1))
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => H (j + 1) * w j)) :
    Summable (fun s => w (J s)) ∧ (∑' s, w (J s)) ≤ C * ∑' j, H (j + 1) * w j := by
  have hle (n : ℕ) := node_sum_le (hcount n) hw hs
  have summ : Summable (fun s => w (J s)) :=
    summable_of_sum_range_le (fun s => hw (J s)) hle
  exact ⟨summ, le_of_tendsto summ.hasSum.tendsto_sum_nat (Eventually.of_forall hle)⟩

end Damping.Waits
