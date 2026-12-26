module

public import Kirchhoff.Cascade.Wiring
public import Kirchhoff.Gevrey.Causal

@[expose] public section

/-!
# Common prefix through the generation of a tested elliptic mark

The compared arrays have the standard number of edges for the smaller
prefix. Except at its artificial end, the common count is the lesser of
the two counts. At the artificial end retain half of the lower bound for
the final incoming stay and drop all further steps.

All nonterminal insertions are concentrated in the middle third of each
affected half. The insertion belongs to the *end* of a matched step, so
the source of every matched step is the image of its common source.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial

/-- Number of complete generations used to compare the two solutions. -/
def cutoff (m : ℕ) := m/4 + 1

theorem test_lt (m : ℕ) : m < 4 * cutoff m := by unfold cutoff; omega

theorem cutoff_le {m N : ℕ} (h : m < 4*N) : cutoff m ≤ N := by unfold cutoff; omega

def common (base : ℕ → ℕ) (m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 4 * cutoff m then base j / 2 else min (a j) (b j)

/-- Conditions on one embedding into an actual prefix. Here B is the
width of a window, L the common cutoff, and N the actual cutoff. -/
structure Plan (m B L N : ℕ) (w v : ℕ → ℕ) : Prop where
  size : L = cutoff m
  upto : L ≤ N
  long : ∀ j, 6 * (B + 2) ≤ w j
  lo : ∀ j, w j ≤ v j
  hi : ∀ j < 4*L, v j ≤ w j + B
  past : ∀ j < m, v j = w j
  terminal : 2 * w (4*L) ≤ v (4*L) ∧ v (4*L) ≤ 2 * w (4*L) + B + 1

variable {m B L N K : ℕ} {w v base : ℕ → ℕ}

/-- Counts and windows are shared, but no phases or matrices are
identified when constructing the embeddings. -/
theorem plans {H : Label → ℕ → Prop} {t : TestId} {x y : Causal.Run}
    (p : Causal.Pair K H base m t x y)
    (hl : ∀ j, 12 * (Causal.budget K + 2) ≤ base j) :
    let w := common base m x.count y.count
    Plan m (Causal.budget K) (cutoff m) x.cutoff w x.count ∧
      Plan m (Causal.budget K) (cutoff m) y.cutoff w y.count := by
  let w := common base m x.count y.count
  have h (j : ℕ) := And.intro (Finset.mem_Icc.mp (p.left j)) (Finset.mem_Icc.mp (p.right j))
  have hw (j : ℕ) : base j / 2 ≤ w j ∧ w j ≤ x.count j ∧ w j ≤ y.count j := by
    have := h j
    unfold w common
    split <;> omega
  have hh (j : ℕ) (hj : j < 4*cutoff m) : base j ≤ w j := by
    have := h j
    unfold w common
    rw [ite_eq_right hj.ne]
    omega
  have hp (j : ℕ) (hj : j < m) : x.count j = w j ∧ y.count j = w j := by
    have := p.past j hj
    unfold w common
    rw [ite_eq_right (hj.trans (test_lt m)).ne]
    omega
  have ht : w (4*cutoff m) = base (4*cutoff m) / 2 := ite_eq_left rfl
  have hb := h (4*cutoff m)
  have hlong (j : ℕ) : 6 * (Causal.budget K + 2) ≤ w j := by
    have := hl j
    have := hw j
    omega
  refine ⟨⟨rfl,cutoff_le p.internal.2.1,hlong,fun j => (hw j).2.1,?_,
    fun j hj => (hp j hj).1,?_⟩,
    ⟨rfl,cutoff_le p.internal.2.2,hlong,fun j => (hw j).2.2,?_,fun j hj => (hp j hj).2,?_⟩⟩
  · intro j hj
    exact (h j).1.2.trans (Nat.add_le_add_right (hh j hj) _)
  · change 2 * w _ ≤ _ ∧ _ ≤ 2 * w _ + _ + 1
    omega
  · intro j hj
    exact (h j).2.2.trans (Nat.add_le_add_right (hh j hj) _)
  · change 2 * w _ ≤ _ ∧ _ ≤ 2 * w _ + _ + 1
    omega

namespace Plan

variable (P : Plan m B L N w v) {s t : Node L w} {e j k : ℕ}

/-- The artificial end has no insertion. -/
def extra (_P : Plan m B L N w v) (j : ℕ) := if j < 4*L then v j - w j else 0

theorem extra_eq (hj : j < 4*L) : w j + P.extra j = v j := by
  rw [extra, ite_eq_left hj, Nat.add_sub_of_le (P.lo j)]

theorem extra_le (j : ℕ) : P.extra j ≤ B := by
  unfold extra
  split
  · rename_i hj
    have := P.hi j hj
    omega
  · omega

theorem extra_past (hj : j < m) : P.extra j = 0 := by simp [extra, P.past j hj]

@[simp] theorem extra_end : P.extra (4*L) = 0 := by simp [extra]

/-- Insertion slots in chronological coordinates. -/
def leftSlot (w : ℕ → ℕ) (e : ℕ) := w e - w e / 2

def rightSlot (w : ℕ → ℕ) (e : ℕ) := w e + 1 + w (e+1) / 2

def pos (e k : ℕ) : ℕ :=
  k + (if leftSlot w e ≤ k then P.extra e else 0)
    + (if rightSlot w e ≤ k then P.extra (e+1) else 0)

theorem pos_strictMono (e : ℕ) : StrictMono (P.pos e) := by
  intro j k hjk
  unfold pos
  split_ifs <;> omega

theorem pos_bounds (e k : ℕ) : k ≤ P.pos e k ∧ P.pos e k ≤ k + 2*B := by
  have := P.extra_le e
  have := P.extra_le (e+1)
  unfold pos
  split_ifs <;> omega

theorem pos_zero (e : ℕ) : P.pos e 0 = 0 := by
  have := P.long e
  unfold pos leftSlot rightSlot
  split_ifs <;> omega

theorem pos_left (hk : k ≤ w e) :
    P.pos e k = k + if leftSlot w e ≤ k then P.extra e else 0 := by
  rw [pos, ite_eq_right (show ¬rightSlot w e ≤ k by unfold rightSlot; omega), add_zero]

theorem pos_right (hk : w e < k) :
    P.pos e k = k + P.extra e + if rightSlot w e ≤ k then P.extra (e+1) else 0 := by
  rw [pos, ite_eq_left (show leftSlot w e ≤ k by unfold leftSlot; omega)]

theorem pos_end (he : e < 4*L) :
    P.pos e (length w e) = v e + 1 + (w (e+1) + P.extra (e+1)) := by
  rw [length, P.pos_right (by omega),
    ite_eq_left (show rightSlot w e ≤ _ by unfold rightSlot; omega), ← P.extra_eq he]
  omega

theorem pos_middle (he : e+1 < 4*L) :
    P.pos e (length w e) = length v e := by
  rw [P.pos_end (by omega), P.extra_eq he, length]

theorem pos_le (he : e < 4*L) (hk : k ≤ length w e) : P.pos e k ≤ length v e := by
  apply ((P.pos_strictMono e).monotone hk).trans
  rw [P.pos_end he, length]
  by_cases h : e+1 < 4*L
  · rw [P.extra_eq h]
  · rw [show e+1 = 4*L by omega, P.extra_end, add_zero]
    exact Nat.add_le_add_left (P.lo _) _

def embed (s : Node L w) : Node N v :=
  node ((edge_lt s).trans_le (Nat.mul_le_mul_left 4 P.upto)) (P.pos_le (edge_lt s) (index_le s))

@[simp] theorem edge_embed (s : Node L w) : edge (P.embed s) = edge s := rfl

@[simp] theorem index_embed (s : Node L w) : index (P.embed s) = P.pos (edge s) (index s) := rfl

@[simp] theorem gen_embed (s : Node L w) : gen (P.embed s) = gen s := rfl

theorem join (h : Join s t) : Join (P.embed s) (P.embed t) := by
  have := edge_lt t
  have := h.1
  refine ⟨h.1,?_,?_⟩
  · rw [index_embed, edge_embed, h.2.1, P.pos_middle (by omega)]
  · rw [index_embed, h.2.2, P.pos_zero]

theorem past_identity (hs : edge s + 1 < m) : index (P.embed s) = index s := by
  simp [pos, P.extra_past hs, P.extra_past (show edge s < m by omega)]

end Plan

end Kirchhoff.Gevrey.Aligned
