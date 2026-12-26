module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Energy update in the one-edge induction

The old model is an orbit. The new model uses a sequence of frozen periodic
orbits with a moving energy parameter. We compare their **losses** before
comparing their energies. The energy radius below contains no term involving
the as yet unchosen active-coordinate radius.
-/

noncomputable section
namespace Damping.Extension

open Finset

/-- The update in (Tsharp) with a prescribed list of actual arc losses. -/
def update (E : ℝ) (loss : ℕ → ℝ) (s : ℕ) : ℝ := E - ∑ u ∈ range s, loss u

/-- The constant C₄. Here A bounds the cost of one departure from the
reference orbit and B bounds the sum of the exponential tails over an edge. -/
def energyRadius (a A B : ℝ) := (a + 1) * (A * B + 2)

variable {E a A B K q ε : ℝ} {s m N : ℕ}
variable {loss model w r d tail : ℕ → ℝ}

@[simp] theorem update_zero (E : ℝ) (loss : ℕ → ℝ) : update E loss 0 = E := by
  simp [update]

theorem update_succ (E : ℝ) (loss : ℕ → ℝ) (s : ℕ) :
    update E loss (s+1) = update E loss s - loss s := by
  simp only [update, sum_range_succ]
  ring

theorem update_unique {e : ℕ → ℝ} (h0 : e 0 = E)
    (hstep : ∀ u < N, e (u+1) = e u - loss u) (hs : s ≤ N) :
    e s = update E loss s := by
  induction s with
  | zero => exact h0.trans (update_zero _ _).symm
  | succ s ih =>
    rw [hstep s hs, update_succ, ih (Nat.le_of_succ_le hs)]

theorem update_sub_le (E : ℝ) (loss model : ℕ → ℝ) (s : ℕ) :
    |update E loss s - update E model s| ≤ ∑ u ∈ range s, |loss u - model u| := by
  rw [abs_sub_comm, update, update, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- Old errors carry the additional small factor in Lemma 4.7. -/
theorem old_difference (hK : 0 ≤ K)
    (hweighted : ∑ u ∈ range s, r u * w u ≤ ε * w s)
    (hstep : ∀ u < s, |loss u - model u| ≤ K * (r u * w u)) :
    ∑ u ∈ range s, |loss u - model u| ≤ (K * ε) * w s := by
  calc
    _ ≤ ∑ u ∈ range s, K * (r u * w u) :=
      sum_le_sum fun u hu => hstep u (mem_range.mp hu)
    _ = K * ∑ u ∈ range s, r u * w u := (mul_sum _ _ _).symm
    _ ≤ K * (ε * w s) := mul_le_mul_of_nonneg_left hweighted hK
    _ = _ := (mul_assoc _ _ _).symm

/-- On the new edge only the leading term, with coefficient A, pays
order q. Both the weighted and the passive-tail errors are made small
after the other box constants are fixed. -/
theorem new_difference (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hstep : ∀ u ∈ Ico m N, |loss u - model u| ≤
       A * q * d u + K * q * w u + tail u)
    (hd : ∑ u ∈ Ico m N, d u ≤ B)
    (hw : K * ∑ u ∈ Ico m N, w u ≤ 1/2)
    (ht : ∑ u ∈ Ico m N, tail u ≤ q/2) :
    ∑ u ∈ Ico m N, |loss u - model u| ≤ (A * B + 1) * q := by
  calc
    _ ≤ ∑ u ∈ Ico m N, (A * q * d u + K * q * w u + tail u) :=
      sum_le_sum hstep
    _ ≤ (A * B + 1) * q := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      have hd' := mul_le_mul_of_nonneg_left hd (mul_nonneg hA hq)
      have hw' := mul_le_mul_of_nonneg_right hw hq
      linarith only [hd', hw', ht]

/-- The energy comparison on every node, including a possible generation
change at the last node. The input bound K is allowed to depend on both
box constants. The conclusion uses C₄ fixed independently of K. -/
theorem energy_box (ha : 1 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hmN : m ≤ N) (hw : ∀ u ≤ N, 0 ≤ w u)
    (hold : ∀ u < m, |loss u - model u| ≤ K * (r u * w u))
    (hweighted : ∀ t ≤ m, ∑ u ∈ range t, r u * w u ≤ ε * w t)
    (hε : K * ε ≤ 1/2)
    (hnew : ∀ u ∈ Ico m N, |loss u - model u| ≤
      A * q * d u + K * q * w u + tail u)
    (hd : ∑ u ∈ Ico m N, d u ≤ B)
    (hwsum : K * ∑ u ∈ Ico m N, w u ≤ 1/2)
    (ht : ∑ u ∈ Ico m N, tail u ≤ q/2)
    (hwm : w m ≤ 2 * q) (hafter : ∀ u, m ≤ u → u ≤ N → q ≤ a * w u)
    (E : ℝ) (hs : s ≤ N) :
    |update E loss s - update E model s| ≤ energyRadius a A B * w s := by
  have hAB := mul_nonneg hA hB
  have hC : 1/2 ≤ energyRadius a A B := by
    have h := mul_nonneg (zero_le_one.trans ha) hAB
    unfold energyRadius
    linarith
  have h0 (t : ℕ) (ht : t ≤ m) :
      ∑ u ∈ range t, |loss u - model u| ≤ 1/2 * w t := by
    apply (old_difference hK (hweighted t ht) (fun u hu => hold u (hu.trans_le ht))).trans
    exact mul_le_mul_of_nonneg_right hε (hw t (ht.trans hmN))
  apply (update_sub_le _ _ _ _).trans
  by_cases hsm : s ≤ m
  · exact (h0 s hsm).trans (mul_le_mul_of_nonneg_right hC (hw s hs))
  have hms : m ≤ s := by omega
  calc
    _ ≤ ∑ u ∈ range N, |loss u - model u| := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono hs) fun _ _ _ => abs_nonneg _
    _ = (∑ u ∈ range m, |loss u - model u|) +
        ∑ u ∈ Ico m N, |loss u - model u| := (sum_range_add_sum_Ico _ hmN).symm
    _ ≤ q + (A * B + 1) * q := by
      refine add_le_add ((h0 m le_rfl).trans ?_) (new_difference hA hq hnew hd hwsum ht)
      linarith only [hwm]
    _ = (A * B + 2) * q := by ring
    _ ≤ (A * B + 2) * ((a + 1) * w s) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hAB])
      exact (hafter s hms hs).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hw s hs))
    _ = _ := by unfold energyRadius; ring

end Damping.Extension

