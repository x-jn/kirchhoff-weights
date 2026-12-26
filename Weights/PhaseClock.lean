module

public import Weights.PhaseBands
public import Weights.StageWeightClock

@[expose] public section

/-!
# Cuts, count windows and the long return interval

The cuts allow arbitrary short and long schedules. In particular the
incoming half at mark 4j belongs to the preceding generation. A past
passive interval for G extends to the short introduction at 4j+2.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Finset
open StageWeight (mark mark_succ)

variable {S H : ℕ → ℝ} {e f : ℕ → ℕ} {M m n K : ℕ}

def wait (S H : ℕ → ℝ) (m : ℕ) := if m%4 = 0 then H (m/4) else S (m/4)

def minimum (S H : ℕ → ℝ) (m : ℕ) := ⌈wait S H m⌉₊

def outgoing (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) := minimum S H m + e m

def steps (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :=
  outgoing S H e m + 1 + minimum S H (m+1)

def middle (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :=
  mark (steps S H e) m

theorem middle_short (a R : ℝ) (H : ℕ → ℝ) (e : ℕ → ℕ) :
    middle (StageWeight.short a R) H e = mark (StageWeight.steps a R H e) := rfl

/-- Index of (m,0), immediately before the central flight. -/
def outCut (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :=
  middle S H e m + minimum S H m + e m

/-- Index of (m−1,1). At mark zero no incoming half is present. -/
def inCut (S H : ℕ → ℝ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => outCut S H e m + 1

@[simp] theorem inCut_next (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    inCut S H e (m+1) = outCut S H e m + 1 := rfl

@[simp] theorem middle_zero (S H : ℕ → ℝ) (e : ℕ → ℕ) :
    middle S H e 0 = 0 := by simp [middle]

theorem middle_next (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    middle S H e (m+1) = inCut S H e (m+1) + minimum S H (m+1) := by
  rw [inCut_next, outCut, middle, middle, mark_succ, steps, outgoing]
  omega

theorem middle_le_out (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    middle S H e m ≤ outCut S H e m := by
  unfold outCut
  omega

theorem in_le_middle (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    inCut S H e m ≤ middle S H e m := by
  cases m with
  | zero => simp [inCut]
  | succ m => rw [middle_next]; exact Nat.le_add_right ..

theorem out_lt_next (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    outCut S H e m < middle S H e (m+1) :=
  (Nat.lt_add_one _).trans_le (in_le_middle S H e (m+1))

theorem middle_strict (S H : ℕ → ℝ) (e : ℕ → ℕ) :
    StrictMono (middle S H e) :=
  strictMono_nat_of_lt_succ fun m =>
    (middle_le_out ..).trans_lt (out_lt_next _ _ _ m)

theorem middle_agree (h : ∀ j < M, e j = f j) (hm : m ≤ M) :
    middle S H e m = middle S H f m := by
  unfold middle mark
  apply sum_congr rfl
  intro j hj
  rw [steps, steps, outgoing, outgoing, h j ((mem_range.mp hj).trans_le hm)]

theorem out_agree (h : ∀ j < M, e j = f j) (hm : m < M) :
    outCut S H e m = outCut S H f m := by
  rw [outCut, outCut, middle_agree h hm.le, h m hm]

theorem in_agree (h : ∀ j < M, e j = f j) (hm : m ≤ M) :
    inCut S H e m = inCut S H f m := by
  cases m with
  | zero => rfl
  | succ m => rw [inCut_next, inCut_next, out_agree h (by omega : m < M)]

/-- Updating the extra outgoing count leaves the whole previous segment,
including the incoming cut at mark M, unchanged. -/
def propose (e : ℕ → ℕ) (M A n : ℕ) := Function.update e M (n-A)

theorem propose_before (e : ℕ → ℕ) (M A n : ℕ) :
    ∀ j < M, propose e M A n j = e j := fun _j hj =>
  Function.update_of_ne hj.ne _ _

theorem propose_bounded {A W : ℕ} (he : ∀ j, e j ≤ W) (hn : n ∈ Icc A (A+W)) :
    ∀ j, propose e M A n j ≤ W := by
  intro j
  by_cases h : j = M
  · subst j
    rw [propose, Function.update_self]
    have := mem_Icc.mp hn
    omega
  · rw [propose, Function.update_of_ne h]
    exact he j

theorem propose_cut (e : ℕ → ℕ) (hn : minimum S H M ≤ n) :
    outCut S H (propose e M (minimum S H M) n) M =
      middle S H e M + n := by
  rw [outCut, middle_agree (propose_before e M (minimum S H M) n) le_rfl]
  simp only [propose, Function.update_self]
  omega

theorem minimum_long (S H : ℕ → ℝ) (l : ℕ) :
    minimum S H (4*l-4) = ⌈H (l-1)⌉₊ := by
  rw [minimum, wait, ite_eq_left (show (4*l-4)%4 = 0 by omega),
    show (4*l-4)/4 = l-1 by omega]

/-- The outer and inner chronological nodes of the passive past band. -/
def pastStart (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (i : Label) :=
  middle S H e (4 * (i.1-K))

def pastStop (S H : ℕ → ℝ) (e : ℕ → ℕ) (i : Label) :=
  middle S H e (introEdge i)

/-- The union of the two return intervals at a mark contains no flight. -/
def inStay (S H : ℕ → ℝ) (e : ℕ → ℕ) (m s : ℕ) : Prop :=
  inCut S H e m ≤ s ∧ s < outCut S H e m

theorem past_covers (S H : ℕ → ℝ) (e : ℕ → ℕ) {i : Label}
    (hj : m ∈ pastBand K i) :
    pastStart S H e K i ≤ middle S H e m ∧
    middle S H e (m+1) ≤ pastStop S H e i := by
  rw [pastBand, mem_Ico] at hj
  have hm := (middle_strict S H e).monotone
  exact ⟨hm hj.1,hm (Nat.succ_le_of_lt hj.2)⟩

/-- A whole interval of at least H_{l−1} expanding returns lies inside
the past band. This statement includes the first G label. -/
theorem long_interval (S H : ℕ → ℝ) (e : ℕ → ℕ) {i : Label}
    (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hne : i ≠ (1,Letter.F)) :
    ∃ s t, pastStart S H e K i ≤ s ∧ s ≤ t ∧ t ≤ pastStop S H e i ∧
      H (i.1-1) ≤ ((t-s : ℕ) : ℝ) ∧ ∀ j, s ≤ j → j < t → inStay S H e (4*i.1-4) j := by
  rcases long_half hK hi hne with ⟨m,hm,heq⟩|hm
  · obtain ⟨hs,ht⟩ := past_covers S H e hm
    refine ⟨inCut S H e (m+1),middle S H e (m+1),?_,in_le_middle ..,ht,?_,?_⟩
    · rw [inCut_next]
      exact hs.trans ((middle_le_out ..).trans (Nat.le_succ _))
    · rw [middle_next, Nat.add_sub_cancel_left, heq, minimum_long]
      exact Nat.le_ceil _
    · intro j hj hk
      rw [← heq]
      exact ⟨hj,hk.trans_le (middle_le_out ..)⟩
  · obtain ⟨hs,ht⟩ := past_covers S H e hm
    refine ⟨_,_,hs,middle_le_out ..,(out_lt_next ..).le.trans ht,?_,?_⟩
    · apply (Nat.le_ceil _).trans
      apply Nat.cast_le.mpr
      rw [outCut, minimum_long]
      omega
    · intro j hj hk
      exact ⟨(in_le_middle ..).trans hj,hk⟩

end Kirchhoff.Weights.Phase
