module

public import Weights.StageWeightRows

@[expose] public section

/-!
# Prefix maxima for the induction

The prefix includes every outgoing choice up to and including edge M.
Its finite maximum is attained. The maximum is taken separately at each
edge before summing, allowing different maximizing prefixes at each stage.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real Filter Finset
open scoped Topology

abbrev Prefix (W M : ℕ) := Fin (M+1) → Fin (W+1)

/-- Continue a prefix with zero extra returns after M. -/
def pad {W M : ℕ} (p : Prefix W M) (m : ℕ) : ℕ :=
  if hm : m < M+1 then (p ⟨m,hm⟩).val else 0

def prefixMass (a R α : ℝ) (K : ℕ) (H : ℕ → ℝ) {W M : ℕ} (p : Prefix W M) : ℝ :=
  row a R α K (steps a R H (pad p)) M

def prefixSup (a R α : ℝ) (K W : ℕ) (H : ℕ → ℝ) (M : ℕ) : ℝ :=
  sSup (Set.range (fun p : Prefix W M => prefixMass a R α K H p))

variable {a R α C η : ℝ} {H : ℕ → ℝ} {L L' : ℕ → ℕ} {K M s W : ℕ}

theorem pad_le (p : Prefix W M) (m : ℕ) : pad p m ≤ W := by
  unfold pad
  split
  next hm => exact Nat.le_of_lt_succ (p ⟨m,hm⟩).isLt
  next => exact Nat.zero_le _

/-- Up to C_(M+1) the final generation and the node weights only depend on
the first M+1 edge lengths. -/
theorem Clock.row_congr (h : Clock a R H L) (h' : Clock a R H L')
    (he : ∀ i ≤ M, L i = L' i) (α : ℝ) (K : ℕ) :
    row a R α K L M = row a R α K L' M := by
  have hm (i : ℕ) (hi : i ≤ M+1) : mark L i = mark L' i := by
    refine sum_congr rfl fun j hj => he j ?_
    have := mem_range.mp hj
    omega
  have hnode (s : ℕ) (hs : s ≤ mark L' (M+1)) : edge L s = edge L' s := by
    have hs' : s ≤ mark L (M+1) := by rw [hm _ le_rfl]; exact hs
    have hleft := h.edge_mono hs'
    have hright := h'.edge_mono hs
    rw [h.edge_mark] at hleft
    rw [h'.edge_mark] at hright
    apply le_antisymm
    · apply h'.le_edge
      rw [← hm _ hleft]
      exact Clock.mark_le _ _
    · apply h.le_edge
      rw [hm _ hright]
      exact Clock.mark_le _ _
  rw [row, row, hm _ le_rfl]
  refine sum_congr rfl fun s hs => ?_
  rw [weight, weight, tail, tail, gen, gen, hnode s (Nat.le_of_lt_succ (mem_range.mp hs)),
    hm M (Nat.le_succ M)]

theorem prefixSup_max (a R α : ℝ) (K W : ℕ) (H : ℕ → ℝ) (M : ℕ) :
    ∃ p : Prefix W M, prefixMass a R α K H p = prefixSup a R α K W H M ∧
      ∀ q : Prefix W M, prefixMass a R α K H q ≤ prefixMass a R α K H p := by
  classical
  let f : Prefix W M → ℝ := prefixMass a R α K H
  obtain ⟨p, _, h⟩ := exists_max_image univ f univ_nonempty
  have hupper : ∀ x ∈ Set.range f, x ≤ f p := by
    rintro _ ⟨q,rfl⟩
    exact h q (mem_univ _)
  refine ⟨p, ?_, fun q => h q (mem_univ _)⟩
  exact le_antisymm (le_csSup (show BddAbove (Set.range f) from ⟨f p, hupper⟩)
    (Set.mem_range_self p)) (csSup_le (Set.range_nonempty f) hupper)

namespace Waits

theorem row_le_prefixSup (h : Waits a R H) (hW : (W : ℝ) ≤ √R)
    (α : ℝ) (K M : ℕ) {extra : ℕ → ℕ} (hw : ∀ m, extra m ≤ W) :
    row a R α K (steps a R H extra) M ≤ prefixSup a R α K W H M := by
  let p : Prefix W M := fun i => ⟨extra i.val, Nat.lt_succ_of_le (hw i.val)⟩
  have he : row a R α K (steps a R H extra) M = prefixMass a R α K H p := by
    refine (h.clock hW hw).row_congr (h.clock hW (pad_le p)) ?_ α K
    intro i hi
    simp only [steps, pad, dite_eq_left (Nat.lt_succ_of_le hi), p]
  obtain ⟨q,hq,hmax⟩ := prefixSup_max a R α K W H M
  exact he.le.trans ((hmax p).trans_eq hq)

theorem prefixSup_nonneg (h : Waits a R H) (hW : (W : ℝ) ≤ √R)
    (α : ℝ) (K M : ℕ) : 0 ≤ prefixSup a R α K W H M := by
  obtain ⟨q,hq,_⟩ := prefixSup_max a R α K W H M
  exact ((h.clock hW (pad_le q)).row_nonneg α K M).trans_eq hq

theorem prefixSup_le (h : Waits a R H) (hW : (W : ℝ) ≤ √R) (hα : 0 < α)
    (hL : Large a R α K) (hD : total a R H ≤ 1) (M : ℕ) :
    prefixSup a R α K W H M ≤ majorant a R α H M := by
  obtain ⟨q,hq,_⟩ := prefixSup_max a R α K W H M
  exact hq.symm.le.trans ((h.clock hW (pad_le q)).row_le hα hL hD M)

theorem prefixSup_summable (h : Waits a R H) (hW : (W : ℝ) ≤ √R)
    (hα : 0 < α) (hL : Large a R α K) (hD : total a R H ≤ 1) :
    Summable (prefixSup a R α K W H) :=
  Summable.of_nonneg_of_le (h.prefixSup_nonneg hW _ _) (h.prefixSup_le hW hα hL hD)
    (h.majorant_summable hα)

theorem prefixSup_total (h : Waits a R H) (hW : (W : ℝ) ≤ √R)
    (hα : 0 < α) (hL : Large a R α K) (hD : total a R H ≤ 1) :
    ∑' M, prefixSup a R α K W H M ≤ 4 * amplitude a α * total a R H :=
  ((h.prefixSup_summable hW hα hL hD).tsum_le_tsum (h.prefixSup_le hW hα hL hD)
    (h.majorant_summable hα)).trans (h.majorant_total hα)

end Waits

variable {T : ℝ → ℕ → ℝ}

/-- (W2) transfers directly to the total cost used for the node bounds. -/
theorem total_tendsto (hT : ∀ᶠ R : ℝ in atTop, Waits a R (T R))
    (hB : Tendsto (fun R => budget a R (T R)) atTop (𝓝 0)) :
    Tendsto (fun R => total a R (T R)) atTop (𝓝 0) := by
  have hu := hB.const_mul a
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hT.mono fun _ h => h.total_nonneg) (hT.mono fun _ h => h.total_le)

/-- Summability and convergence to zero are both asserted. -/
theorem prefixSup_tendsto (hT : ∀ᶠ R : ℝ in atTop, Waits a R (T R))
    (hB : Tendsto (fun R => budget a R (T R)) atTop (𝓝 0)) (hα : 0 < α) (K W : ℕ) :
    (∀ᶠ R : ℝ in atTop, Summable (prefixSup a R α K W (T R))) ∧
    Tendsto (fun R => ∑' M, prefixSup a R α K W (T R) M) atTop (𝓝 0) := by
  have hd := total_tendsto hT hB
  have hu := hd.const_mul (4 * amplitude a α)
  rw [mul_zero] at hu
  have hp : ∀ᶠ R : ℝ in atTop, Waits a R (T R) ∧ (W : ℝ) ≤ √R ∧ Large a R α K ∧
      total a R (T R) ≤ 1 := by
    filter_upwards [hT, Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (W : ℝ)),
      eventually_large a hα K, hd.eventually_le_const zero_lt_one]
      with R h hW hL hD using ⟨h,hW,hL,hD⟩
  refine ⟨hp.mono fun _ h => h.1.prefixSup_summable h.2.1 hα h.2.2.1 h.2.2.2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_⟩
  · exact hp.mono fun _ h => tsum_nonneg (h.1.prefixSup_nonneg h.2.1 α K)
  · exact hp.mono fun _ h => h.1.prefixSup_total h.2.1 hα h.2.2.1 h.2.2.2

/-- The same bound for every comparison at every stage, after fixing a
single lower threshold on R. It can be used as the loss sequence of an
induction of scalar tests. -/
theorem small_loss (hT : ∀ᶠ R : ℝ in atTop, Waits a R (T R))
    (hB : Tendsto (fun R => budget a R (T R)) atTop (𝓝 0)) (hα : 0 < α)
    (K W : ℕ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop,
      let D := fun M => C * prefixSup a R α K W (T R) M
      (∀ M, 0 ≤ D M) ∧ Summable D ∧ (∑' M, D M) ≤ η ∧
      ∀ extra : ℕ → ℕ, (∀ m, extra m ≤ W) →
        ∀ M, C * row a R α K (steps a R (T R) extra) M ≤ D M := by
  obtain ⟨hs, ht⟩ := prefixSup_tendsto hT hB hα K W
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  filter_upwards [hT, Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (W : ℝ)),
    hs, ht'.eventually_le_const hη] with R h hW hsum htot
  refine ⟨fun M => mul_nonneg hC (h.prefixSup_nonneg hW α K M),
    hsum.mul_left C, ?_, fun _ hw M => mul_le_mul_of_nonneg_left
    (h.row_le_prefixSup hW α K M hw) hC⟩
  rw [tsum_mul_left]
  exact htot

end Kirchhoff.Weights.StageWeight

