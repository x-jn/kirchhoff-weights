module

public import Kirchhoff.Gevrey.AlignedWalk

@[expose] public section

/-!
# Lifting chronological stamps and summing skipped returns

The map on chronological stamps respects both copies of every internal
middle. At most four marks can differ inside the common prefix, each with
at most B additional incoming returns and B additional outgoing returns.
The artificial terminal count contributes no insertion. The resulting
bound on the total number of skipped steps holds on every subinterval.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Finset

namespace Plan

variable {m B L N : ℕ} {w v : ℕ → ℕ} (P : Plan m B L N w v)
  {s t : Node L w} {e j r : ℕ}

include P in
theorem past_offset (he : e < m) : offset v e = offset w e := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [length, length, P.past i (by omega), P.past (i+1) (by omega)]

include P in
theorem past_length (he : e+1 < m) : length v e = length w e := by
  rw [length,length,P.past e (by omega),P.past _ he]

theorem past_stamp (hs : edge s + 1 < m) : stamp (P.embed s) = stamp s := by
  rw [stamp,stamp,P.past_identity hs,edge_embed,P.past_offset (by omega)]

theorem offset_eq (he : e < 4*L) :
    offset v e = offset w e + ∑ j ∈ range e, (P.extra j + P.extra (j+1)) := by
  unfold offset
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hu := mem_range.mp hi
  rw [length,length,← P.extra_eq (show i < 4*L by omega),
    ← P.extra_eq (show i+1 < 4*L by omega)]
  omega

theorem extra_sum : ∑ j ∈ range (4*L), P.extra j ≤ 4*B := by
  have hc := P.size
  unfold cutoff at hc
  have hz : ∑ j ∈ range m, P.extra j = 0 :=
    sum_eq_zero fun _ hj => P.extra_past (mem_range.mp hj)
  have h := sum_le_sum (s := range (4*L-m)) (fun j _ => P.extra_le (m+j))
  rw [sum_const,card_range,smul_eq_mul] at h
  conv_lhs => rw [← Nat.add_sub_of_le (show m ≤ 4*L by omega),sum_range_add,hz,zero_add]
  exact h.trans (Nat.mul_le_mul_right B (by omega))

theorem insertion_sum : ∑ j ∈ range (4*L), (P.extra j + P.extra (j+1)) ≤ 8*B := by
  have hs := sum_range_succ' P.extra (4*L)
  rw [sum_range_succ,P.extra_end,add_zero] at hs
  have := P.extra_sum
  rw [sum_add_distrib]
  omega

theorem stamp_bounds (s : Node L w) :
    stamp s ≤ stamp (P.embed s) ∧ stamp (P.embed s) ≤ stamp s + 8*B := by
  let f (j : ℕ) := P.extra j + P.extra (j+1)
  have hl : ∑ j ∈ range (edge s), f j + f (edge s) ≤ 8*B := by
    rw [← sum_range_succ]
    exact (sum_le_sum_of_subset (range_mono (edge_lt s))).trans P.insertion_sum
  have hp : index s ≤ P.pos (edge s) (index s) ∧
      P.pos (edge s) (index s) ≤ index s + f (edge s) := by
    unfold pos f
    split_ifs <;> omega
  change (∑ j ∈ range (edge s), f j) + f (edge s) ≤ 8*B at hl
  rw [stamp,stamp,index_embed,edge_embed,P.offset_eq (edge_lt s)]
  unfold f at *
  omega

/-- Outside the common interval the same map is extended with slope one. -/
def clock (r : ℕ) : ℕ :=
  descend (fun s => stamp (P.embed s)) (min r (offset w (4*L))) + (r - offset w (4*L))

@[simp] theorem clock_stamp (s : Node L w) : P.clock (stamp s) = stamp (P.embed s) := by
  rw [clock, min_eq_left (stamp_le s), Nat.sub_eq_zero_of_le (stamp_le s), add_zero]
  exact descend_apply (fun _ _ h => (P.join h).stamp_eq) s

include P in
theorem terminal_node : ∃ s : Node L w, Final s ∧ stamp s = offset w (4*L) := by
  have hc := P.size
  unfold cutoff at hc
  have he : 4*L-1 < 4*L := by omega
  have hl : length w (4*L-1) ≤ length w (4*L-1) := le_rfl
  refine ⟨node he hl,⟨by rw [edge_node]; omega,rfl⟩,?_⟩
  rw [stamp,index_node,edge_node,← offset_succ,show 4*L-1+1 = 4*L by omega]

theorem clock_terminal :
    P.clock (offset w (4*L)) + (v (4*L) - w (4*L)) = offset v (4*L) := by
  obtain ⟨s,hs,hf⟩ := P.terminal_node
  have ha : offset v (4*L) = offset v (edge s) + v (edge s) + 1 + v (4*L) := by
    conv_lhs => rw [← hs.1,offset_succ,length,hs.1]
    omega
  rw [← hf,clock_stamp,stamp,P.final_pos hs,edge_embed,ha]
  have := P.lo (4*L)
  omega

theorem clock_tail (hr : offset w (4*L) ≤ r) :
    P.clock r = P.clock (offset w (4*L)) + (r - offset w (4*L)) := by
  simp [clock,min_eq_right hr]

theorem clock_bounds (r : ℕ) : r ≤ P.clock r ∧ P.clock r ≤ r + 8*B := by
  rcases lt_or_ge r (offset w (4*L)) with hr | hr
  · obtain ⟨s,t,_,rfl⟩ := step_at hr
    rw [clock_stamp]
    exact P.stamp_bounds s
  · obtain ⟨s,hs,hf⟩ := P.terminal_node
    have hh := P.stamp_bounds s
    rw [P.clock_tail hr,← hf,P.clock_stamp]
    omega

theorem clock_step (h : Step s t) :
    P.clock (stamp s + 1) = P.clock (stamp s) + 1 + P.gap s t := by
  rw [← h.stamp_eq,clock_stamp,clock_stamp,P.stamp_gap h]

theorem clock_incr (r : ℕ) :
    P.clock r + 1 ≤ P.clock (r+1) ∧ P.clock (r+1) ≤ P.clock r + 1 + B := by
  rcases lt_or_ge r (offset w (4*L)) with hr | hr
  · obtain ⟨s,t,h,rfl⟩ := step_at hr
    rw [P.clock_step h]
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (P.gap_le h) _⟩
  · rw [P.clock_tail (show offset w (4*L) ≤ r+1 by omega),P.clock_tail hr]
    omega

theorem clock_strictMono : StrictMono P.clock :=
  strictMono_nat_of_lt_succ fun r => (P.clock_incr r).1

theorem clock_offset (he : e < 4*L) : P.clock (offset w e) = offset v e := by
  have hs := P.clock_stamp (node he (Nat.zero_le (length w e)))
  simpa only [stamp, index_embed, edge_embed, index_node, edge_node, P.pos_zero, add_zero] using hs

@[simp] theorem clock_zero : P.clock 0 = 0 := by
  have hc := P.size
  unfold cutoff at hc
  simpa only [offset_zero] using P.clock_offset (show 0 < 4*L by omega)

/-- Number of actual returns omitted just after a matched return. -/
def skips (r : ℕ) := P.clock (r+1) - (P.clock r + 1)

theorem skips_stamp (h : Step s t) : P.skips (stamp s) = P.gap s t := by
  rw [skips,P.clock_step h,Nat.add_sub_cancel_left]

theorem skips_le (r : ℕ) : P.skips r ≤ B := by
  have := P.clock_incr r
  unfold skips
  omega

theorem clock_succ (r : ℕ) : P.clock (r+1) = P.clock r + 1 + P.skips r :=
  (Nat.add_sub_of_le (P.clock_incr r).1).symm

theorem clock_sum (r : ℕ) : P.clock r = r + ∑ j ∈ range r, P.skips j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [P.clock_succ,ih,sum_range_succ]
    omega

theorem sum_skips (a b : ℕ) : ∑ r ∈ Ico a b, P.skips r ≤ 8*B := by
  have h := (P.clock_bounds b).2
  rw [P.clock_sum] at h
  have hs : Ico a b ⊆ range b := fun _ hr => mem_range.mpr (mem_Ico.mp hr).2
  exact (sum_le_sum_of_subset hs).trans (Nat.le_of_add_le_add_left h)

/-- At any earlier middle and throughout the preceding interval the
flattened chronology agrees exactly. -/
theorem clock_past (he : e < m) (hr : r ≤ offset w e) : P.clock r = r := by
  have hc := P.size
  have hlt := test_lt m
  have hh := P.clock_offset (show e < 4*L by omega)
  rw [P.past_offset he,P.clock_sum] at hh
  have h : ∑ j ∈ range r, P.skips j ≤ ∑ j ∈ range (offset w e), P.skips j :=
    sum_le_sum_of_subset (range_mono hr)
  rw [P.clock_sum]
  omega

theorem clock_valid (hr : r ≤ offset w (4*L)) : P.clock r ≤ offset v (4*N) := by
  refine (P.clock_strictMono.monotone hr).trans ?_
  have hh := P.clock_terminal
  exact (show P.clock (offset w (4*L)) ≤ offset v (4*L) by omega).trans
    ((offset_strictMono _).monotone (Nat.mul_le_mul_left _ P.upto))

end Plan

theorem edge_exists (w : ℕ → ℕ) (r : ℕ) : ∃ e, r < offset w (e+1) := by
  have h : ∀ j, j ≤ offset w j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have := length_pos w j
      rw [offset_succ]
      omega
  exact ⟨r, h (r+1)⟩

/-- At a shared node the generation of the departing step is used. -/
def chronologicalGen (w : ℕ → ℕ) (r : ℕ) := Nat.find (edge_exists w r) / 4

theorem gen_stamp {w : ℕ → ℕ} {L : ℕ} {s t : Node L w} (h : Step s t) :
    chronologicalGen w (stamp s) = gen s := by
  have hi : stamp s < offset w (edge s+1) := by
    have hu := (stamp_range t).2
    rw [h.stamp_eq, ← h.1] at hu
    exact hu
  have he : Nat.find (edge_exists w (stamp s)) = edge s := by
    apply le_antisymm (Nat.find_min' (edge_exists w (stamp s)) (m := edge s) hi)
    by_contra! hlt
    exact (not_lt_of_ge (((offset_strictMono w).monotone hlt).trans
      (stamp_range s).1)) (Nat.find_spec (edge_exists w (stamp s)))
  rw [chronologicalGen,he,gen]

/-- Sum a function on actual step sources by summing its constant value
on each edge. The duplicated middle never counts as an extra step. -/
theorem sum_stamps {w : ℕ → ℕ} (f g : ℕ → ℝ) (L : ℕ)
    (h : ∀ s t : Node L w, Step s t → f (stamp s) = g (edge s)) :
    (∑ r ∈ range (offset w (4*L)), f r) = ∑ e ∈ range (4*L), (length w e:ℝ) * g e := by
  have aux (e : ℕ) (he : e ≤ 4*L) :
      (∑ r ∈ range (offset w e), f r) = ∑ i ∈ range e, (length w i:ℝ) * g i := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [offset_succ,sum_range_add,ih (by omega),sum_range_succ]
      have hh (j : ℕ) (hj : j ∈ range (length w e)) : f (offset w e+j) = g e := by
        have hj' := mem_range.mp hj
        exact h (node he hj'.le) (node he hj') ⟨rfl,rfl⟩
      rw [sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul]
  exact aux _ le_rfl

theorem sum_generations {w : ℕ → ℕ} (g : ℕ → ℝ) (L : ℕ) :
    (∑ r ∈ range (offset w (4*L)), g (chronologicalGen w r)) =
      ∑ e ∈ range (4*L), (length w e:ℝ) * g (e/4) :=
  sum_stamps _ _ L (fun _ _ h => congrArg g (gen_stamp h))

end Kirchhoff.Gevrey.Aligned
