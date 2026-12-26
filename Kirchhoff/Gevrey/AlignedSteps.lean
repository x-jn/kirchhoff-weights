module

public import Kirchhoff.Gevrey.Aligned

@[expose] public section

/-!
# Matched sources and inserted returns

The first actual step from an embedded source is always the matched one.
All possible extra steps come immediately after it. We keep the original
edge index and both copies of every middle. The distance to a cut can
change only in a deep part of a stay. The final incoming stay is treated
separately because both embeddings end inside that stay.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial

variable {m B L N : ℕ} {w v : ℕ → ℕ}

/-- The node is in the middle third of its actual half-stay. -/
structure Central (s : Node N v) : Prop where
  lower : v (chart s) ≤ 3 * depth s
  upper : 3 * depth s ≤ 2 * v (chart s)

def Final (s : Node L w) : Prop := edge s + 1 = 4*L ∧ index s = length w (edge s)

namespace Plan

variable (P : Plan m B L N w v) {s t : Node L w} {e j k : ℕ}

theorem pos_cut (he : e < 4*L) : P.pos e (w e) = v e := by
  rw [P.pos_left le_rfl, ite_eq_left (show leftSlot w e ≤ w e by unfold leftSlot; omega),
    P.extra_eq he]

theorem pos_flight (he : e < 4*L) : P.pos e (w e + 1) = v e + 1 := by
  have := P.long (e+1)
  rw [P.pos_right (by omega), ite_eq_right (show ¬rightSlot w e ≤ w e + 1 by
    unfold rightSlot; omega), ← P.extra_eq he]
  omega

theorem pos_iff (he : e < 4*L) : P.pos e k ≤ v e ↔ k ≤ w e := by
  rw [← P.pos_cut he, (P.pos_strictMono e).le_iff_le]

@[simp] theorem chart_embed (s : Node L w) : chart (P.embed s) = chart s := by
  simp only [chart, index_embed, edge_embed, P.pos_iff (edge_lt s)]

@[simp] theorem internal_embed (s : Node L w) : internal (P.embed s) = internal s := by
  simp [internal]

@[simp] theorem omitted_embed (s : Node L w) : omitted (P.embed s) = omitted s := by
  simp [omitted]

theorem depth_left (hs : index s ≤ w (edge s)) :
    depth (P.embed s) = depth s + if index s < leftSlot w (edge s) then P.extra (edge s) else 0 := by
  simp only [depth, index_embed, edge_embed, P.pos_iff (edge_lt s)]
  rw [ ite_eq_left hs,
    ite_eq_left hs, P.pos_left hs, ← P.extra_eq (edge_lt s)]
  split_ifs <;> omega

theorem depth_right (hs : w (edge s) < index s) :
    depth (P.embed s) = depth s +
      if rightSlot w (edge s) ≤ index s then P.extra (edge s+1) else 0 := by
  simp only [depth, index_embed, edge_embed, P.pos_iff (edge_lt s)]
  rw [ ite_eq_right hs.not_ge,
    ite_eq_right hs.not_ge, P.pos_right hs, ← P.extra_eq (edge_lt s)]
  split <;> omega

theorem depth_bounds (s : Node L w) :
    depth s ≤ depth (P.embed s) ∧ depth (P.embed s) ≤ depth s + B := by
  rcases le_or_gt (index s) (w (edge s)) with h | h
  · have := P.extra_le (edge s)
    rw [P.depth_left h]
    split <;> omega
  · have := P.extra_le (edge s+1)
    rw [P.depth_right h]
    split <;> omega

theorem time_eq_of_depth_eq (hd : depth (P.embed s) = depth s) :
    (Wiring.time (P.embed s)).val = (Wiring.time s).val := by
  rw [Wiring.index_time, Wiring.index_time, index_embed, edge_embed]
  simp only [depth, index_embed, edge_embed, P.pos_iff (edge_lt s)] at hd
  have := P.pos_iff (k := index s) (edge_lt s)
  split at hd <;> omega

/-- Either nominal signed times agree, or both profiles are deep on the
same side of the flight, with a displacement of at most B. -/
theorem time_split (s : Node L w) :
    (Wiring.time (P.embed s)).val = (Wiring.time s).val ∨
      (w (chart s) ≤ 3 * depth s ∧ depth s ≤ depth (P.embed s) ∧
        depth (P.embed s) ≤ depth s + B ∧ m ≤ chart s ∧ chart s < 4*L) := by
  by_cases he : depth (P.embed s) = depth s
  · exact Or.inl (P.time_eq_of_depth_eq he)
  right
  refine ⟨?_, (P.depth_bounds s).1, (P.depth_bounds s).2, ?_⟩
  · rcases le_or_gt (index s) (w (edge s)) with h | h
    · rw [P.depth_left h] at he
      rw [chart, ite_eq_left h, depth, ite_eq_left h]
      unfold leftSlot at he
      split at he <;> omega
    · rw [P.depth_right h] at he
      rw [chart, ite_eq_right h.not_ge, depth, ite_eq_right h.not_ge]
      have := P.long (edge s+1)
      unfold rightSlot at he
      split at he <;> omega
  · have h : P.extra (chart s) ≠ 0 := by
      intro hz
      apply he
      rcases le_or_gt (index s) (w (edge s)) with h | h
      · rw [chart, ite_eq_left h] at hz
        simp [P.depth_left h,hz]
      · rw [chart, ite_eq_right h.not_ge] at hz
        simp [P.depth_right h,hz]
    have hlt : chart s < 4*L := by
      by_contra h'
      exact h (ite_eq_right h')
    exact ⟨le_of_not_gt (fun h' => h (P.extra_past h')),hlt⟩

/-- Number of inserted returns *after* the matched step. -/
def gap (s t : Node L w) := index (P.embed t) - (index (P.embed s) + 1)

theorem index_lt (h : Step s t) : index (P.embed s) < index (P.embed t) := by
  rw [index_embed, index_embed, ← h.1, h.2]
  exact P.pos_strictMono _ (Nat.lt_succ_self _)

theorem index_gap (h : Step s t) :
    index (P.embed s) + 1 + P.gap s t = index (P.embed t) := Nat.add_sub_of_le (P.index_lt h)

theorem gap_eq (h : Step s t) :
    P.gap s t =
      if index t = leftSlot w (edge t) then P.extra (edge t)
      else if index t = rightSlot w (edge t) then P.extra (edge t+1) else 0 := by
  have hl : leftSlot w (edge t) < rightSlot w (edge t) := by unfold leftSlot rightSlot; omega
  rw [gap, index_embed, index_embed, h.1, h.2, pos, pos]
  split_ifs <;> omega

theorem gap_le (h : Step s t) : P.gap s t ≤ B := by
  rw [P.gap_eq h]
  split_ifs
  · exact P.extra_le _
  · exact P.extra_le _
  · omega

theorem gap_slot (h : Step s t) (hg : 0 < P.gap s t) :
    (index t = leftSlot w (edge t) ∨ index t = rightSlot w (edge t)) ∧
      P.gap s t = P.extra (chart t) := by
  have h' := P.gap_eq h
  rw [chart]
  unfold leftSlot rightSlot at *
  split_ifs at h' ⊢ <;> omega

theorem gap_info (h : Step s t) (hg : 0 < P.gap s t) :
    chart s = chart t ∧ depth t = w (chart t) / 2 ∧
      m ≤ chart t ∧ chart t < 4*L ∧ gen s ≤ m/4 ∧ m/4 ≤ gen s + 1 := by
  obtain ⟨hs,he⟩ := P.gap_slot h hg
  have hp : m ≤ chart t := le_of_not_gt (fun hc => by rw [he,P.extra_past hc] at hg; omega)
  have ht : chart t < 4*L := by
    by_contra h'
    rw [he,extra,ite_eq_right h'] at hg
    omega
  have hc := P.size
  unfold cutoff at hc
  have he' := edge_lt s
  have hpair := h.2
  have := P.long (edge t+1)
  refine ⟨?_,?_,hp,ht,?_,?_⟩
  · rw [chart, chart, h.1]
    unfold leftSlot rightSlot at hs
    split_ifs <;> omega
  · unfold leftSlot rightSlot at hs
    unfold depth chart
    split <;> omega
  · unfold gen
    omega
  · rw [gen, h.1]
    unfold chart at hp
    split at hp <;> omega

end Plan

end Kirchhoff.Gevrey.Aligned
