module

public import Weights.StageWeightPrefix

@[expose] public section

/-!
# Stage weights and convergence of old coordinates

This is the full set of weight estimates for Lemma 7.4.  A single lower
threshold on the initial frequency works for all stages and all possible
prefixes.  The last two theorems are applications to an arbitrary sequence
of coordinate changes satisfying the estimates of Proposition 7.5.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real Filter Finset
open scoped Topology

variable {a R α C : ℝ} {H : ℕ → ℝ} {T : ℝ → ℕ → ℝ} {K M s W : ℕ}

/-- All four clauses of the weight lemma. The second clause uses a
maximum over every admissible prefix at each stage. The bound on the
history is stronger than a fixed multiple of the final weight. -/
theorem uniform (hT : ∀ᶠ R : ℝ in atTop, Waits a R (T R))
    (hB : Tendsto (fun R => budget a R (T R)) atTop (𝓝 0)) (hα : 0 < α) (K W : ℕ) :
    Tendsto (fun R => ∑' M, prefixSup a R α K W (T R) M) atTop (𝓝 0) ∧
    ∀ᶠ R : ℝ in atTop,
      Summable (prefixSup a R α K W (T R)) ∧
      (∑' M, prefixSup a R α K W (T R) M) ≤ 4 * amplitude a α * total a R (T R) ∧
      ∀ extra : ℕ → ℕ, (∀ m, extra m ≤ W) →
        let L := steps a R (T R) extra
        Clock a R (T R) L ∧ Summable (row a R α K L) ∧
        ∀ M,
          let w := weight a R α K L M
          Admissible a α L (mark L (M+1)) w ∧
          (∀ s ≤ mark L (M+1), delta a R α K M ≤ w s ∧ w s ≤ 2 * varrho a R (gen L s)) ∧
          (∑ s ∈ range (mark L (M+1)+1), w s) ≤ prefixSup a R α K W (T R) M ∧
          (∀ s ≤ mark L (M+1), ∑ t ∈ range s, varrho a R (gen L t) * w t ≤
            24 * total a R (T R) * (a ^ 2 * w s)) ∧
          (∀ s ≤ mark L (M+1), ∀ t ≤ s, w t ≤
            min (a ^ (gen L s - gen L t)) (a ^ 2) * w s) ∧
          (∀ l, l+K+3 ≤ M/4 → ∀ s ≤ mark L (4*(l+K+1)), w s ≤ 2 * delta a R α K M) ∧
          (∀ l, M/4 ≤ l+K+2 → eps a R α l ^ ((1:ℝ) / 4) ≤ delta a R α K M) := by
  refine ⟨(prefixSup_tendsto hT hB hα K W).2, ?_⟩
  filter_upwards [hT, Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (W : ℝ)),
    eventually_large a hα K, (total_tendsto hT hB).eventually_le_const zero_lt_one]
    with R h hW hL hD
  refine ⟨h.prefixSup_summable hW hα hL hD, h.prefixSup_total hW hα hL hD, ?_⟩
  intro extra hx
  have hc := h.clock hW hx
  refine ⟨hc, hc.row_summable hα hL hD, ?_⟩
  intro M
  refine ⟨hc.admissible hα K M, fun s hs => ⟨hc.delta_le .., hc.weight_le hα hL hs⟩,
    h.row_le_prefixSup hW α K M hx, fun _ hs => hc.history hα hL hs, ?_,
    fun _ hl _ hs => hc.old hα hl hs, fun _ hl => h.recent hα hl⟩
  intro s hs t ht
  rw [min_def]
  split
  · exact hc.compare hα K M ht
  · exact hc.local_compare hα hL ht hs

variable {lengths : ℕ → ℕ → ℕ}

/-- Uniform summability of one chronological column. Each row may use a
different calendar. The finitely many positions before the node first
appears are irrelevant to the assertion. -/
theorem column_summable (hc : ∀ M, Clock a R H (lengths M))
    (hα : 0 < α) (hL : Large a R α K) (hD : total a R H ≤ 1) (s : ℕ) :
    Summable (fun M => weight a R α K (lengths M) M s) := by
  rw [← summable_nat_add_iff s]
  apply Summable.of_nonneg_of_le (fun i => ((hc (i+s)).weight_pos ..).le) _
    ((summable_nat_add_iff s).mpr ((hc 0).waits.majorant_summable hα))
  intro i
  have hi := hc (i+s)
  have hs : s ≤ mark (lengths (i+s)) (i+s+1) :=
    (show s ≤ i+s+1 by omega).trans (hi.strictMono.id_le _)
  exact (hi.weight_le_row α K hs).trans (hi.row_le hα hL hD _)

variable {X : Type*} [PseudoMetricSpace X]

/-- Summability of the total correction across all already present nodes.
The array only has to satisfy the estimates through the old middle.
There is no restriction on coordinates outside the old domain. -/
theorem old_segment_variation (hc : ∀ M, Clock a R H (lengths M))
    (hα : 0 < α) (hL : Large a R α K) (hD : total a R H ≤ 1) (hC : 0 ≤ C)
    (x : ℕ → ℕ → X) (hx : ∀ M, ∀ s ≤ mark (lengths M) M,
      dist (x M s) (x (M+1) s) ≤ C * weight a R α K (lengths M) M s) :
    let changes := fun M => ∑ s ∈ range (mark (lengths M) M + 1), dist (x M s) (x (M+1) s)
    Summable changes ∧ ∑' M, changes M ≤ C * (4 * amplitude a α * total a R H) := by
  let changes := fun M => ∑ s ∈ range (mark (lengths M) M + 1), dist (x M s) (x (M+1) s)
  have hu (M : ℕ) : changes M ≤ C * majorant a R α H M := by
    have h := hc M
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.row_le hα hL hD M) hC)
    rw [row, Finset.mul_sum]
    have hm := h.strictMono (Nat.lt_succ_self M)
    apply le_trans (b := ∑ s ∈ range (mark (lengths M) M + 1),
      C * weight a R α K (lengths M) M s)
    · exact sum_le_sum fun s hs => hx M s (Nat.le_of_lt_succ (mem_range.mp hs))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm.le))
        (fun _ _ _ => mul_nonneg hC (h.weight_pos ..).le)
  have hs := ((hc 0).waits.majorant_summable hα).mul_left C
  have hsum : Summable changes :=
    Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => dist_nonneg) hu hs
  refine ⟨hsum, (hsum.tsum_le_tsum hu hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((hc 0).waits.majorant_total hα) hC

/-- The actual coordinate-limit argument also allows an arbitrary finite
number of exceptional stages before the label and node both occur. -/
theorem coordinate_limit [CompleteSpace X] (hc : ∀ M, Clock a R H (lengths M))
    (hα : 0 < α) (hL : Large a R α K) (hD : total a R H ≤ 1)
    (s : ℕ) (x : ℕ → X)
    (hx : ∀ᶠ M in atTop, dist (x M) (x (M+1)) ≤ C * weight a R α K (lengths M) M s) :
    Summable (fun M => dist (x M) (x (M+1))) ∧ ∃ u, Tendsto x atTop (𝓝 u) := by
  have hs := (column_summable hc hα hL hD s).mul_left C
  obtain ⟨n, hn⟩ := eventually_atTop.mp hx
  have hsum : Summable (fun M => dist (x M) (x (M+1))) := by
    rw [← summable_nat_add_iff n]
    exact Summable.of_nonneg_of_le (fun _ => dist_nonneg)
      (fun j => hn (j+n) (Nat.le_add_left _ _)) ((summable_nat_add_iff n).mpr hs)
  exact ⟨hsum, cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := x) hsum)⟩

end Kirchhoff.Weights.StageWeight

