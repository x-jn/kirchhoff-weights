module

public import Kirchhoff.Gevrey.AlignedSteps

@[expose] public section

/-!
# The actual steps between two consecutive embedded nodes

All skipped returns and both of their endpoints are inside the middle
third of one half-stay. Only the matched step needs comparison with
an active derivative. The artificial end has an extra actual return
available for estimating the final internal difference.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial

namespace Plan

variable {m B L N : ℕ} {w v : ℕ → ℕ} (P : Plan m B L N w v) {s t : Node L w}

/-- Index zero is the actual endpoint of the step from the embedded source.
The last index is the aligned image of the next common node. -/
def walk (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) : Node N v :=
  node (edge_lt (P.embed t))
    ((Nat.add_le_add_left hj (index (P.embed s)+1)).trans ((P.index_gap h).le.trans
      (index_le (P.embed t))))

@[simp] theorem edge_walk (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    edge (P.walk h j hj) = edge t := rfl

@[simp] theorem index_walk (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    index (P.walk h j hj) = index (P.embed s) + 1 + j := rfl

@[simp] theorem walk_end (h : Step s t) : P.walk h (P.gap s t) le_rfl = P.embed t :=
  node_ext rfl (P.index_gap h)

theorem matched (h : Step s t) : Step (P.embed s) (P.walk h 0 (Nat.zero_le _)) :=
  ⟨h.1,rfl⟩

theorem inserted (h : Step s t) (j : ℕ) (hj : j < P.gap s t) :
    Step (P.walk h j hj.le) (P.walk h (j+1) hj) := ⟨rfl,rfl⟩

theorem step_of_gap_zero (h : Step s t) (hg : P.gap s t = 0) :
    Step (P.embed s) (P.embed t) := by
  exact ⟨h.1, by simpa only [hg, Nat.add_zero] using (P.index_gap h).symm⟩

theorem walk_le (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    index (P.embed s) < index (P.walk h j hj) ∧
      index (P.walk h j hj) ≤ index (P.embed t) := by
  have := P.index_gap h
  rw [index_walk]
  omega

theorem walk_chart (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    chart (P.walk h j hj) = chart t := by
  obtain ⟨hl,hu⟩ := P.walk_le h j hj
  rw [chart, edge_walk, chart]
  rcases le_or_gt (index t) (w (edge t)) with ht | ht
  · rw [ite_eq_left ht, ite_eq_left]
    exact hu.trans ((P.pos_iff (edge_lt t)).mpr ht)
  · have hl' : v (edge t) ≤ index (P.embed s) := by
      rw [index_embed, h.1, ← P.pos_cut (edge_lt t)]
      exact (P.pos_strictMono _).monotone (by have := h.2; omega)
    rw [ite_eq_right ht.not_ge, ite_eq_right (hl'.trans_lt hl).not_ge]

theorem matched_chart (h : Step s t) :
    chart (P.embed s) = chart (P.walk h 0 (Nat.zero_le _)) ↔ chart s = chart t := by
  rw [P.chart_embed, P.walk_chart]

theorem walk_depth (h : Step s t) (hg : 0 < P.gap s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    depth t ≤ depth (P.walk h j hj) ∧ depth (P.walk h j hj) ≤ depth t + P.gap s t := by
  obtain ⟨hs,he⟩ := P.gap_slot h hg
  have hp := P.index_gap h
  rw [P.index_embed t] at hp
  rw [depth, depth, edge_walk, index_walk]
  have hu := P.extra_eq (edge_lt t)
  rcases hs with hl | hr
  · have ht : index t ≤ w (edge t) := hl.le.trans (Nat.sub_le ..)
    rw [chart, ite_eq_left ht] at he
    rw [P.pos_left ht, ite_eq_left hl.ge] at hp
    rw [ite_eq_left ht]
    split <;> omega
  · have ht : w (edge t) < index t := by unfold rightSlot at hr; omega
    rw [chart, ite_eq_right ht.not_ge] at he
    rw [P.pos_right ht, ite_eq_left hr.ge] at hp
    rw [ite_eq_right ht.not_ge]
    split <;> omega

theorem walk_central (h : Step s t) (hg : 0 < P.gap s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    Central (P.walk h j hj) := by
  have hd := P.walk_depth h hg j hj
  have hm := (P.gap_info h hg).2.1
  have hc := P.long (chart t)
  have hu := P.hi _ (P.gap_info h hg).2.2.2.1
  have hl := P.lo (chart t)
  have hb := P.gap_le h
  constructor <;> rw [P.walk_chart] <;> omega

theorem walk_stamp (h : Step s t) (j : ℕ) (hj : j ≤ P.gap s t) :
    stamp (P.walk h j hj) = stamp (P.embed s) + 1 + j := by
  simp only [stamp,edge_walk,index_walk,edge_embed,h.1,Nat.add_assoc]

theorem stamp_gap (h : Step s t) :
    stamp (P.embed t) = stamp (P.embed s) + 1 + P.gap s t := by
  simpa only [P.walk_end] using P.walk_stamp h (P.gap s t) le_rfl

theorem final_pos (hs : Final s) :
    index (P.embed s) = v (edge s) + 1 + w (4*L) := by
  rw [index_embed, hs.2, P.pos_end (edge_lt s), hs.1, P.extra_end, add_zero]

theorem final_chart (hs : Final s) : chart (P.embed s) = 4*L := by
  rw [chart_embed, chart_end hs.2, hs.1]

theorem final_depth (hs : Final s) : depth (P.embed s) = w (4*L) := by
  rw [depth, P.final_pos hs, edge_embed, ite_eq_right (by omega)]
  omega

theorem final_central (hs : Final s) : Central (P.embed s) := by
  have := P.long (4*L)
  have := P.terminal
  constructor <;> rw [P.final_chart hs,P.final_depth hs] <;> omega

/-- A further return beyond the artificial endpoint is available in the
actual table, even if that table ends in this generation. -/
theorem final_next (hs : Final s) :
    ∃ u : Node N v, Step (P.embed s) u ∧ chart u = 4*L ∧ depth u = w (4*L) + 1 ∧
      Central u := by
  have := P.long (4*L)
  have := P.terminal
  have hl : index (P.embed s) + 1 ≤ length v (edge s) := by
    rw [P.final_pos hs,length,hs.1]
    omega
  let u : Node N v := node (edge_lt (P.embed s)) hl
  have hu : index u = v (edge s) + 1 + w (4*L) + 1 := congrArg (·+1) (P.final_pos hs)
  have he : edge u = edge s := rfl
  have hc : chart u = 4*L := by
    rw [chart, hu, he, ite_eq_right (by omega), hs.1]
  have hd : depth u = w (4*L) + 1 := by
    rw [depth, hu, he, ite_eq_right (by omega)]
    omega
  refine ⟨u,⟨rfl,rfl⟩,hc,hd,?_⟩
  constructor <;> rw [hc,hd] <;> omega

theorem final_planar (hs : Final s) : edge (P.embed s) % 2 ≠ 0 := by
  have := hs.1
  rw [edge_embed]
  omega

theorem joined_table {E : Type*} {x : Node N v → E}
    (hx : ∀ a b, Join a b → x a = x b) (h : Join s t) : x (P.embed s) = x (P.embed t) :=
  hx _ _ (P.join h)

/-- Total mismatch between the true target of the matched step and the
next embedded node. The estimate also covers a step without insertions. -/
theorem inserted_cost {E : Type*} [NormedAddCommGroup E] (h : Step s t)
    (x : Node N v → E) (η : ℝ)
    (hi : 0 < P.gap s t → ∀ a b : Node N v, Step a b → edge a = edge t →
      chart a = chart t → chart b = chart t → Central a → Central b → ‖x b - x a‖ ≤ η) :
    ‖x (P.embed t) - x (P.walk h 0 (Nat.zero_le _))‖ ≤ (P.gap s t : ℝ) * η := by
  have aux (j : ℕ) (hj : j ≤ P.gap s t) :
      ‖x (P.walk h j hj) - x (P.walk h 0 (Nat.zero_le _))‖ ≤ (j : ℝ) * η := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hg : 0 < P.gap s t := Nat.zero_lt_of_lt hj
      have step := hi hg _ _ (P.inserted h j hj) rfl (P.walk_chart h _ _) (P.walk_chart h _ _)
        (P.walk_central h hg _ _) (P.walk_central h hg _ _)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (x (P.walk h j (Nat.le_of_succ_le hj))) _).trans
        ((add_le_add step (ih (Nat.le_of_succ_le hj))).trans_eq (by push_cast; ring))
  simpa only [P.walk_end] using aux (P.gap s t) le_rfl

/-- The two sides may skip at different marks. Each source is aligned
exactly, so no estimate on the norm of the common derivative is needed. -/
theorem recurrence_cost {N' : ℕ} {v' : ℕ → ℕ} (Q : Plan m B L N' w v')
    {E : Type*} [NormedAddCommGroup E] (h : Step s t)
    (x : Node N v → E) (y : Node N' v' → E) (A : E → E) {δ η : ℝ} (hη : 0 ≤ η)
    (hm : ‖(x (P.walk h 0 (Nat.zero_le _)) - y (Q.walk h 0 (Nat.zero_le _))) -
      A (x (P.embed s) - y (Q.embed s))‖ ≤ δ)
    (hx : ‖x (P.embed t) - x (P.walk h 0 (Nat.zero_le _))‖ ≤ (P.gap s t : ℝ) * η)
    (hy : ‖y (Q.embed t) - y (Q.walk h 0 (Nat.zero_le _))‖ ≤ (Q.gap s t : ℝ) * η) :
    ‖(x (P.embed t) - y (Q.embed t)) - A (x (P.embed s) - y (Q.embed s))‖ ≤
      δ + 2 * B * η := by
  let a := x (P.walk h 0 (Nat.zero_le _))
  let b := y (Q.walk h 0 (Nat.zero_le _))
  rw [show (x (P.embed t) - y (Q.embed t)) - A (x (P.embed s) - y (Q.embed s)) =
    (a-b-A (x (P.embed s) - y (Q.embed s))) +
      ((x (P.embed t)-a) - (y (Q.embed t)-b)) by abel]
  refine (norm_add_le ..).trans ((add_le_add hm
    ((norm_sub_le ..).trans (add_le_add hx hy))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (P.gap_le h)) hη,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (Q.gap_le h)) hη]

end Plan

end Kirchhoff.Gevrey.Aligned
