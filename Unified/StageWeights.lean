module

public import Unified.StageRows
public import Unified.StageItinerary

@[expose] public section

/-!
# Weight lemma and summability of corrections

The clock is the one in §3, including the integer waits. The maximum is
taken separately at each stage before summation. Consequently the time
schedule on the left of each estimate may depend on the stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Filter Finset
open scoped Topology

variable {a R α C : ℝ} {U S H : ℕ → ℝ} {K W M : ℕ} {p : ℕ → ℕ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

/-- A common threshold for all the estimates in Lemma 7.4. -/
theorem Family.uniform (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (K W : ℕ) :
    Tendsto (fun R => ∑' M, prefixSup a R α (𝒰 R) (𝒮 R) (ℋ R) K W M) atTop (𝓝 0) ∧
    ∀ᶠ R : ℝ in atTop,
      let U := 𝒰 R
      let S := 𝒮 R
      let H := ℋ R
      Summable (prefixSup a R α U S H K W) ∧
      (∑' M, prefixSup a R α U S H K W M) ≤ 4 * amplitude a α W * total a R U H ∧
      ∀ p : ℕ → ℕ, Allowed S H W p →
        Ratios a α (nodeGen S H p) (radius a R U S H p) ∧
        (∀ n, ∑ s ∈ range n, radius a R U S H p s ≤ count W * total a R U H) ∧
        ∀ M,
          let w := weight a R α U S H p K M
          let N := middle S H p (M+1)
          Ratios a α (nodeGen S H p) w ∧
          (∀ s ≤ N, delta α S K M ≤ w s ∧ w s ≤ 2 * radius a R U S H p s) ∧
          (∑ s ∈ range (N+1), w s) ≤ prefixSup a R α U S H K W M ∧
          (∀ s ≤ N, ∑ t ∈ range s, radius a R U S H p t * w t ≤
            (count W * total a R U H * a ^ 2) * w s) ∧
          (∀ s ≤ N, ∀ t ≤ s, w t ≤
            min (a ^ (nodeGen S H p s - nodeGen S H p t)) (a ^ 2) * w s) ∧
          (∀ l, l+K+3 ≤ M/4 → ∀ s ≤ middle S H p (4*(l+K+1)), w s ≤ 2 * delta α S K M) ∧
          (∀ l, M/4 ≤ l+K+2 → cutoff α S l ^ ((1:ℝ) / 4) ≤ delta α S K M) := by
  refine ⟨h.maxima_tendsto hα K W, ?_⟩
  filter_upwards [h.ready hα K] with R t
  refine ⟨t.summable W,t.sum_maxima W,fun p hp => ⟨t.radius_ratios hα _,t.sum_radius hp,?_⟩⟩
  intro M
  refine ⟨t.ratios hα p K M,fun _ hs => ⟨t.delta_le ..,t.weight_le hs⟩,
    row_le_prefixSup a R α _ K M hp,fun _ hs => t.history hp hs,?_,
    fun _ hl _ hs => t.old hp hl hs,fun _ hl => t.recent hα hl⟩
  intro s hs u hu
  rw [min_def]
  split
  · exact t.compare hα K M hu
  · exact t.local_compare hp hu hs

namespace Ready

variable {q : ℕ → ℕ → ℕ}

/-- A column remains summable even when every row uses a different prefix. -/
theorem column_summable (h : Ready a R α U S H K) (hq : ∀ M, Allowed S H W (q M)) (s : ℕ) :
    Summable (fun M => weight a R α U S H (q M) K M s) := by
  rw [← summable_nat_add_iff s]
  apply Summable.of_nonneg_of_le (fun _ => (h.weight_pos ..).le) _
    ((summable_nat_add_iff s).mpr (h.summable W))
  intro i
  have hs : s ≤ middle S H (q (i+s)) (i+s+1) :=
    (show s ≤ i+s+1 by omega).trans ((middle_strictMono ..).id_le _)
  exact (h.weight_le_row α K hs).trans (row_le_prefixSup a R α U K _ (hq _))

variable {X : Type*} [PseudoMetricSpace X]

/-- Variation of every old node, summed jointly over nodes and stages. -/
theorem old_segment_variation (h : Ready a R α U S H K)
    (hq : ∀ M, Allowed S H W (q M)) (hC : 0 ≤ C)
    (x : ℕ → ℕ → X) (hx : ∀ M, ∀ s ≤ middle S H (q M) M,
      dist (x M s) (x (M+1) s) ≤ C * weight a R α U S H (q M) K M s) :
    let changes := fun M => ∑ s ∈ range (middle S H (q M) M + 1), dist (x M s) (x (M+1) s)
    Summable changes ∧ ∑' M, changes M ≤ C * (4 * amplitude a α W * total a R U H) := by
  let changes := fun M => ∑ s ∈ range (middle S H (q M) M + 1), dist (x M s) (x (M+1) s)
  have hu (M : ℕ) : changes M ≤ C * prefixSup a R α U S H K W M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_le_prefixSup a R α U K M (hq M)) hC)
    rw [row, Finset.mul_sum]
    have hm := middle_mono S H (q M) (Nat.le_succ M)
    apply le_trans (b := ∑ s ∈ range (middle S H (q M) M + 1),
      C * weight a R α U S H (q M) K M s)
    · exact sum_le_sum fun s hs => hx M s (Nat.le_of_lt_succ (mem_range.mp hs))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
        (fun _ _ _ => mul_nonneg hC (h.weight_pos ..).le)
  have hs := (h.summable W).mul_left C
  have hsum : Summable changes :=
    Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => dist_nonneg) hu hs
  refine ⟨hsum, (hsum.tsum_le_tsum hu hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h.sum_maxima W) hC

/-- No restrictions before the label and the node have both appeared. -/
theorem coordinate_limit [CompleteSpace X] (h : Ready a R α U S H K)
    (hq : ∀ M, Allowed S H W (q M)) (s : ℕ) (x : ℕ → X)
    (hx : ∀ᶠ M in atTop, dist (x M) (x (M+1)) ≤ C * weight a R α U S H (q M) K M s) :
    Summable (fun M => dist (x M) (x (M+1))) ∧ ∃ u, Tendsto x atTop (𝓝 u) := by
  have hs := (h.column_summable hq s).mul_left C
  obtain ⟨n, hn⟩ := eventually_atTop.mp hx
  have hsum : Summable (fun M => dist (x M) (x (M+1))) := by
    rw [← summable_nat_add_iff n]
    exact Summable.of_nonneg_of_le (fun _ => dist_nonneg)
      (fun j => hn (j+n) (Nat.le_add_left _ _)) ((summable_nat_add_iff n).mpr hs)
  exact ⟨hsum, cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := x) hsum)⟩

end Ready
end Kirchhoff.Unified.Stage
