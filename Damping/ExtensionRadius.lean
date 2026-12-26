module

public import Damping.ExtensionWeights
public import Damping.GrowthNodes

@[expose] public section

/-!
# Uniform weighted prefix estimate

The resulting bounds involve the original summable quantity Hⱼ Υⱼ/λⱼ
and hold for each prefix, including one ending on the new edge.
-/

noncomputable section
namespace Damping.Extension

open Damping.Waits Finset

variable {r : ℕ → ℝ} {α δ a R : ℝ} {m s t u L N : ℕ} {J : ℕ → ℕ} {U H : ℕ → ℝ}

/-- The first generation crossing before the middle and the final
crossing after the middle account for the two factors of a. -/
theorem weight_prefix_le (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hJ : Monotone J)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hL : 2 * Real.log a ≤ α * L)
    (hgap : ∀ i k, i ≤ k → k ≤ m → (J k - J i - 1) * L ≤ k - i)
    (hus : u ≤ s) (hstep : J s ≤ J m + 1) :
    weight (fun i => err U R a (J i)) α δ m u ≤
      a ^ 2 * weight (fun i => err U R a (J i)) α δ m s := by
  let w := weight (fun i => err U R a (J i)) α δ m
  have hw : 0 < w s := weight_pos (err_pos hR ha hU _) hδ
  have ha0 := zero_lt_one.trans ha
  have ha2 : a * w s ≤ a ^ 2 * w s := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha0.le ha.le) hw.le
  by_cases hs : s ≤ m
  · exact (weight_old_le hR ha hU hmono hJ hα hδ hL hus hs (hgap _ _ hus hs)).trans ha2
  by_cases hu : m ≤ u
  · exact (weight_after_le hR ha hU hmono hJ hδ hu hus hstep).trans ha2
  have hum : u ≤ m := by omega
  have hms : m ≤ s := by omega
  have hold : w u ≤ a * w m :=
    weight_old_le hR ha hU hmono hJ hα hδ hL hum le_rfl (hgap _ _ hum le_rfl)
  have hnew : w m ≤ a * w s :=
    weight_after_le hR ha hU hmono hJ hδ le_rfl hms hstep
  rw [sq, mul_assoc]
  exact hold.trans (mul_le_mul_of_nonneg_left hnew ha0.le)

/-- Sum of all error scales on a finite prefix relative to H3. -/
theorem radius_sum_le {C : ℝ} (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hH : ∀ j, 0 ≤ H j) (hC : 0 ≤ C)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hcount : ∀ j, (((range N).filter (fun s => J s = j)).card : ℝ) ≤ C * H (j+1)) :
    ∑ s ∈ range N, err U R a (J s) ≤ C * (a * ∑' j, H j * U j / freq R a j) := by
  obtain ⟨h1, _, h2, h3⟩ := shifted_cost hR ha hU hmono hH hs 1
  rw [pow_one] at h2
  exact (node_sum_le hcount (fun j => (err_pos hR ha hU j).le) h1).trans
    (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (zero_lt_one.trans ha).le)) hC)

/-- The second estimate of Lemma 4.7, with an explicit uniform factor.
As the H3 total tends to zero, so does the multiplier of the target weight. -/
theorem weighted_prefix {C : ℝ} (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hJ : Monotone J) (hH : ∀ j, 0 ≤ H j) (hC : 0 ≤ C)
    (hs : Summable (fun j => H j * U j / freq R a j))
    (hcount : ∀ j, (((range s).filter (fun u => J u = j)).card : ℝ) ≤ C * H (j+1))
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hL : 2 * Real.log a ≤ α * L)
    (hgap : ∀ i k, i ≤ k → k ≤ m → (J k - J i - 1) * L ≤ k - i)
    (hstep : J s ≤ J m + 1) :
    ∑ u ∈ range s, err U R a (J u) * weight (fun i => err U R a (J i)) α δ m u ≤
      (C * (a * ∑' j, H j * U j / freq R a j) * a ^ 2) *
         weight (fun i => err U R a (J i)) α δ m s := by
  let w := weight (fun i => err U R a (J i)) α δ m
  have hw : 0 < w s := weight_pos (err_pos hR ha hU _) hδ
  calc
    _ ≤ ∑ u ∈ range s, err U R a (J u) * (a ^ 2 * w s) := by
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (err_pos hR ha hU _).le
      exact weight_prefix_le hR ha hU hmono hJ hα hδ hL hgap (mem_range.mp hu).le hstep
    _ = (∑ u ∈ range s, err U R a (J u)) * (a ^ 2 * w s) := (sum_mul _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc (C * _)]
      exact mul_le_mul_of_nonneg_right (radius_sum_le hR ha hU hmono hH hC hs hcount)
        (mul_nonneg (sq_nonneg _) hw.le)

end Damping.Extension

