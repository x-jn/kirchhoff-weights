module

public import Unified.StageCalendar
public import Damping.ExtensionSums
public import Weights.StageWeightPrefix

@[expose] public section

/-!
# Maximum loss over prefixes

The upper bound for a single row depends just on its generation. It is
valid before maximizing over all admissible prefixes. In particular a
different maximizing prefix may be used for each row.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Finset Filter
open Damping.Extension (cutDistance)
open Weights.StageWeight (Prefix pad pad_le sum_blocks_le)
open scoped Topology

def row (a R α : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ) (K M : ℕ) : ℝ :=
  ∑ s ∈ range (middle S H p (M+1) + 1), weight a R α U S H p K M s

def amplitude (a α : ℝ) (W : ℕ) : ℝ :=
  2 * (1 - exp (-(α/2)))⁻¹ * a + count W + 2 * (6 + (W:ℝ))

def outgoing (S H : ℕ → ℝ) {W M : ℕ} (q : Prefix W M) (n : ℕ) : ℕ :=
  incoming S H n + pad q n

def prefixSup (a R α : ℝ) (U S H : ℕ → ℝ) (K W M : ℕ) : ℝ :=
  sSup (Set.range fun q : Prefix W M => row a R α U S H (outgoing S H q) K M)

variable {a R α : ℝ} {U S H : ℕ → ℝ} {p p' : ℕ → ℕ} {K M W s t l : ℕ}

theorem outgoing_allowed (S H : ℕ → ℝ) (q : Prefix W M) :
    Allowed S H W (outgoing S H q) :=
  fun m => ⟨Nat.le_add_right _ _, Nat.add_le_add_left (pad_le q m) _⟩

theorem amplitude_pos (ha : 1 < a) (hα : 0 < α) (W : ℕ) : 0 < amplitude a α W := by
  have ha0 := zero_lt_one.trans ha
  have hr : 0 < 1 - exp (-(α/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold amplitude count
  positivity

theorem prefixSup_max (a R α : ℝ) (U S H : ℕ → ℝ) (K W M : ℕ) :
    ∃ p : Prefix W M, row a R α U S H (outgoing S H p) K M = prefixSup a R α U S H K W M ∧
      ∀ q : Prefix W M, row a R α U S H (outgoing S H q) K M ≤
        row a R α U S H (outgoing S H p) K M := by
  classical
  let f := fun q : Prefix W M => row a R α U S H (outgoing S H q) K M
  obtain ⟨p, _, h⟩ := exists_max_image univ f univ_nonempty
  have hupper : ∀ x ∈ Set.range f, x ≤ f p := by
    rintro _ ⟨q,rfl⟩
    exact h q (mem_univ _)
  refine ⟨p, ?_, fun q => h q (mem_univ _)⟩
  exact le_antisymm (le_csSup (show BddAbove (Set.range f) from ⟨f p, hupper⟩)
    (Set.mem_range_self p)) (csSup_le (Set.range_nonempty f) hupper)

theorem middle_congr (he : ∀ i ≤ M, p i = p' i) (S H : ℕ → ℝ) {n : ℕ} (hn : n ≤ M+1) :
    middle S H p n = middle S H p' n := by
  unfold middle nodeStart
  refine sum_congr rfl fun j hj => ?_
  rw [edgeSteps, edgeSteps, he j (by have := mem_range.mp hj; omega)]

theorem nodeGen_congr (he : ∀ i ≤ M, p i = p' i) (hs : s ≤ middle S H p (M+1)) :
    nodeGen S H p s = nodeGen S H p' s := by
  rcases hs.eq_or_lt with h|h
  · rw [h, nodeGen_middle, middle_congr he S H le_rfl, nodeGen_middle]
  let m := generation (edgeSteps S H p) (fun i => by unfold edgeSteps; omega) s
  have hm : middle S H p m ≤ s ∧ s < middle S H p (m+1) :=
    mem_Ico.mp (generation_mem (g := edgeSteps S H p) (fun i => by unfold edgeSteps; omega) s)
  have hlt := (middle_strictMono S H p).lt_iff_lt.mp (hm.1.trans_lt h)
  rw [nodeGen_of_edge _ _ _ hm.1 hm.2, nodeGen_of_edge _ _ _ (m := m)]
  · rw [← middle_congr he S H hlt.le]
    exact hm.1
  · rw [← middle_congr he S H (by omega)]
    exact hm.2

theorem weight_congr (he : ∀ i ≤ M, p i = p' i) (hs : s ≤ middle S H p (M+1)) :
    weight a R α U S H p K M s = weight a R α U S H p' K M s := by
  unfold weight Damping.Extension.weight radius
  rw [nodeGen_congr he hs, middle_congr he S H (Nat.le_succ M)]

theorem row_le_prefixSup (a R α : ℝ) (U : ℕ → ℝ) (K M : ℕ) (hp : Allowed S H W p) :
    row a R α U S H p K M ≤ prefixSup a R α U S H K W M := by
  let q : Prefix W M := fun i => ⟨p i.val - incoming S H i.val,
    by have h := hp i.val; omega⟩
  have he : ∀ i ≤ M, p i = outgoing S H q i := by
    intro i hi
    simp only [outgoing, pad, dite_eq_left (Nat.lt_succ_of_le hi), q]
    exact (Nat.add_sub_of_le (hp i).1).symm
  have hr : row a R α U S H p K M = row a R α U S H (outgoing S H q) K M := by
    rw [row, row, ← middle_congr he S H le_rfl]
    exact sum_congr rfl fun i hi => weight_congr he (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨u,hu,hmax⟩ := prefixSup_max a R α U S H K W M
  exact hr.le.trans ((hmax q).trans_eq hu)

namespace Schedule

theorem row_nonneg (h : Schedule a R U S H) (α : ℝ) (p : ℕ → ℕ) (K M : ℕ) :
    0 ≤ row a R α U S H p K M :=
  sum_nonneg fun _ _ => (h.weight_pos ..).le

theorem prefixSup_nonneg (h : Schedule a R U S H) (α : ℝ) (K W M : ℕ) :
    0 ≤ prefixSup a R α U S H K W M := by
  obtain ⟨p,hp,_⟩ := prefixSup_max a R α U S H K W M
  exact (h.row_nonneg α _ K M).trans_eq hp

theorem weight_le_row (h : Schedule a R U S H) (α : ℝ) (K : ℕ)
    (hs : s ≤ middle S H p (M+1)) :
    weight a R α U S H p K M s ≤ row a R α U S H p K M :=
  single_le_sum (f := weight a R α U S H p K M) (fun _ _ => (h.weight_pos ..).le)
    (mem_range.mpr (Nat.lt_succ_of_le hs))

end Schedule

namespace Ready

theorem before_le (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hs : s ≤ middle S H p M) :
    weight a R α U S H p K M s ≤
      exp (-(α/2) * (cutDistance (middle S H p M) s : ℝ)) * (a * err U R a (M/4)) +
      radius a R U S H p s * err U R a (M/4) := by
  obtain ⟨L,hL,hS⟩ := h.separation
  have hu := Damping.Extension.old_decay h.rpos h.growth h.one h.Umono (nodeGen_mono S H p)
    h.alpha.le hL hs le_rfl (nodeGen_gap h.Sle h.Smono h.Hmono h.upper hp hS _ _ hs)
  rw [nodeGen_middle, Nat.sub_self, Nat.cast_zero, mul_zero, exp_zero, mul_one] at hu
  unfold weight Damping.Extension.weight
  refine add_le_add (hu.trans_eq ?_) ((h.floor M).trans ?_)
  · rw [cutDistance, ite_eq_left hs, show -(α / 2) * ((middle S H p M - s : ℕ) : ℝ) =
        -α * ((middle S H p M - s : ℕ) : ℝ) / 2 by ring]
    ring
  · rw [sq]
    exact mul_le_mul (h.err_anti (gen_le S H p (hs.trans
      (middle_mono S H p (Nat.le_succ _))))) (h.err_anti (Nat.le_succ _))
      (h.errpos _).le (h.radius_pos _ _).le

theorem sum_before (h : Ready a R α U S H K) (hp : Allowed S H W p) (M : ℕ) :
    ∑ s ∈ range (middle S H p M), weight a R α U S H p K M s ≤
      (2 * (1 - exp (-(α/2)))⁻¹ * a + count W) * err U R a (M/4) := by
  let n := middle S H p M
  calc
    _ ≤ ∑ s ∈ range n, (exp (-(α/2) * (cutDistance n s : ℝ)) * (a * err U R a (M/4)) +
      radius a R U S H p s * err U R a (M/4)) :=
      sum_le_sum fun _ hs => h.before_le hp (mem_range.mp hs).le
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_mul, mul_assoc]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right
        ((h.sum_radius hp n).trans (mul_le_of_le_one_right (count_nonneg _) h.small))
        (h.errpos _).le)
      exact mul_le_mul_of_nonneg_right
        (Damping.Extension.cut_exp_sum _ _ (half_pos h.alpha))
        (mul_nonneg h.apos.le (h.errpos _).le)

theorem sum_after (h : Ready a R α U S H K) (hp : Allowed S H W p) (M : ℕ) :
    ∑ i ∈ range (edgeSteps S H p M + 1),
      weight a R α U S H p K M (middle S H p M + i) ≤
      2 * (6 + (W:ℝ)) * (H (M/4+1) * err U R a (M/4)) := by
  calc
    _ ≤ ∑ _ ∈ range (edgeSteps S H p M + 1), 2 * err U R a (M/4) := by
      refine sum_le_sum fun i hi => (h.weight_le ?_).trans ?_
      · rw [middle_succ]
        exact Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hi)) _
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hr := h.radius_anti p (Nat.le_add_right (middle S H p M) i)
        simpa only [radius, nodeGen_middle] using hr
    _ = ((edgeSteps S H p M : ℝ) + 1) * (2 * err U R a (M/4)) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((6 + (W:ℝ)) * H (M/4+1)) * (2 * err U R a (M/4)) :=
      mul_le_mul_of_nonneg_right (by linarith only [(h.edge_bound hp M).2, h.Hle (M/4+1)])
        (mul_nonneg (by norm_num) (h.errpos _).le)
    _ = _ := by ring

theorem row_le (h : Ready a R α U S H K) (hp : Allowed S H W p) (M : ℕ) :
    row a R α U S H p K M ≤
      amplitude a α W * (H (M/4+1) * err U R a (M/4)) := by
  have hr : 0 < 1 - exp (-(α/2)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos h.alpha)))
  have hh := h.apos
  rw [row, middle_succ, Nat.add_assoc, sum_range_add, amplitude, add_mul]
  refine add_le_add ((h.sum_before hp M).trans ?_) (h.sum_after hp M)
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (h.errpos _).le (h.Hle _)) (by unfold count; positivity)

theorem prefixSup_le (h : Ready a R α U S H K) (W M : ℕ) :
    prefixSup a R α U S H K W M ≤
      amplitude a α W * (H (M/4+1) * err U R a (M/4)) := by
  obtain ⟨q,hq,_⟩ := prefixSup_max a R α U S H K W M
  exact hq.symm.le.trans (h.row_le (outgoing_allowed S H q) M)

theorem partial_maxima (h : Ready a R α U S H K) (W n : ℕ) :
    ∑ M ∈ range n, prefixSup a R α U S H K W M ≤
      4 * amplitude a α W * total a R U H := by
  calc
    _ ≤ ∑ M ∈ range n, amplitude a α W * (H (M/4+1) * err U R a (M/4)) :=
      sum_le_sum fun _ _ => h.prefixSup_le _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_blocks_le h.finite_shift h.nonneg n)
        (amplitude_pos h.growth h.alpha W).le).trans_eq (by unfold total; ring)

theorem summable (h : Ready a R α U S H K) (W : ℕ) :
    Summable (prefixSup a R α U S H K W) :=
  summable_of_sum_range_le (h.prefixSup_nonneg α K W) (h.partial_maxima W)

theorem sum_maxima (h : Ready a R α U S H K) (W : ℕ) :
    ∑' M, prefixSup a R α U S H K W M ≤ 4 * amplitude a α W * total a R U H :=
  (h.summable W).tsum_le_of_sum_range_le (h.partial_maxima W)

end Ready

theorem Family.maxima_tendsto {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (K W : ℕ) :
    Tendsto (fun R => ∑' M, prefixSup a R α (𝒰 R) (𝒮 R) (ℋ R) K W M) atTop (𝓝 0) := by
  have hu := h.total_tendsto.const_mul (4 * amplitude a α W)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((h.ready hα K).mono fun _ t => tsum_nonneg (t.prefixSup_nonneg α K W))
    ((h.ready hα K).mono fun _ t => t.sum_maxima W)

end Kirchhoff.Unified.Stage

