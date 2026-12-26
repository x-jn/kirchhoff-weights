module

public import Kirchhoff.Gevrey.AlignedClock
public import Kirchhoff.Gevrey.CausalSamples

@[expose] public section

/-!
# Return indexing and phase comparison across the middle insertions

Index each half from its cut, reversing the chronological order on the
outgoing side. In both orientations the same injection then describes
the matched steps. Its complement is a single central interval. Moving
that interval to the end of the sum gives the comparison of the recorded
angles without comparing a long suffix at equal cut depths.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Finset

/-- Index of a matched return at cut depth j in the longer table. -/
def scatter (n d j : ℕ) := if j < n/2 then j else j+d

theorem scatter_lt {j n : ℕ} (hj : j < n) (d : ℕ) : scatter n d j < n+d := by
  unfold scatter
  split <;> omega

theorem scatter_mono (n d : ℕ) : StrictMono (scatter n d) := by
  intro j k h
  unfold scatter
  split_ifs <;> omega

theorem scatter_shift (n d j : ℕ) :
    j ≤ scatter n d j ∧ scatter n d j ≤ j+d ∧
      (j = scatter n d j ∨ n/2 ≤ j ∧ n/2 ≤ scatter n d j) := by
  unfold scatter
  split <;> omega

theorem scatter_cover {n d j : ℕ} (h : j < n+d) :
    (∃ i < n, scatter n d i = j) ∨ (∃ i < d, n/2+i = j) := by
  by_cases h₁ : j < n/2
  · exact .inl ⟨j,by omega,ite_eq_left h₁⟩
  by_cases h₂ : j < n/2+d
  · exact .inr ⟨j-n/2,by omega,by omega⟩
  exact .inl ⟨j-d,by omega,by unfold scatter; split <;> omega⟩

theorem scatter_sum (n d : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (n+d), f j) =
      (∑ j ∈ range n, f (scatter n d j)) + ∑ j ∈ range d, f (n/2+j) := by
  let k := n/2
  have h₁ : (∑ j ∈ range n, f (scatter n d j)) =
      (∑ j ∈ range k, f j) + ∑ j ∈ range (n-k), f (k+d+j) := by
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le (show k ≤ n by unfold k; omega)]
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl (fun _ hj => congrArg f (ite_eq_left (mem_range.mp hj)))
    · refine sum_congr rfl (fun j _ => congrArg f ?_)
      unfold scatter k
      split <;> omega
  rw [h₁]
  conv_lhs => rw [show n+d = k+d+(n-k) by unfold k; omega, sum_range_add, sum_range_add]
  unfold k
  abel

theorem aligned_scatter {n n' d : ℕ} {θ δ κ : ℝ} (hn : n+d = n')
    (u v : ℕ → ℝ) (hm : ∀ j < n, |v (scatter n d j) - u j| ≤ δ)
    (he : ∀ j < d, |v (n/2+j) - θ| ≤ κ) :
    Causal.Aligned n n' (∑ j ∈ range n, u j) (∑ j ∈ range n', v j) θ δ κ := by
  subst n'
  let a (j : ℕ) := if j < n then v (scatter n d j) else v (n/2 + (j-n))
  refine ⟨u,a,rfl,?_,?_,?_⟩
  · rw [scatter_sum, sum_range_add]
    congr 1
    · exact sum_congr rfl fun _ hj => (ite_eq_left (mem_range.mp hj)).symm
    · exact sum_congr rfl fun j _ => by simp [a]
  · intro j hj
    simpa only [a, ite_eq_left hj] using hm j hj
  · intro j hj
    simpa [a] using he j (by omega)

/-- The actual chronological slot of the return at index j measured
outwards from the cut. An outgoing slot excludes the central flight. -/
def slot (w : ℕ → ℕ) (r j : ℕ) :=
  if r % 2 = 0 then w (r/2) - 1 - j else w (r/2) + 1 + j

variable {m B L N r j k : ℕ} {w v : ℕ → ℕ}

theorem mark_left (hr : r % 2 = 0) : halfMark r = r/2 := by unfold halfMark; omega

theorem mark_right (hr : r % 2 ≠ 0) : halfMark r = r/2+1 := by unfold halfMark; omega

theorem slot_lt (hj : j < w (halfMark r)) : slot w r j < length w (r/2) := by
  rw [slot, length]
  split
  · rename_i h
    rw [mark_left h] at hj
    omega
  · rename_i h
    rw [mark_right h] at hj
    omega

def returnSource (hr : r/2 < 4*L) (hj : j < w (halfMark r)) : Node L w :=
  node hr (slot_lt hj).le

def returnTarget (hr : r/2 < 4*L) (hj : j < w (halfMark r)) : Node L w :=
  node hr (slot_lt hj)

theorem return_step (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    Step (returnSource hr hj) (returnTarget hr hj) := ⟨rfl,rfl⟩

@[simp] theorem source_edge (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    edge (returnSource hr hj) = r/2 := rfl

@[simp] theorem source_slot (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    index (returnSource hr hj) = slot w r j := rfl

@[simp] theorem target_slot (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    index (returnTarget hr hj) = slot w r j + 1 := rfl

theorem return_chart (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    chart (returnSource hr hj) = halfMark r ∧ chart (returnTarget hr hj) = halfMark r := by
  change (if slot w r j ≤ w (r/2) then r/2 else r/2+1) = _ ∧
    (if slot w r j+1 ≤ w (r/2) then r/2 else r/2+1) = _
  by_cases h : r % 2 = 0
  · rw [mark_left h] at hj ⊢
    rw [slot,ite_eq_left h]
    split_ifs <;> omega
  · rw [mark_right h,slot,ite_eq_right h]
    split_ifs <;> omega

theorem return_depth (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    depth (returnSource hr hj) = (if r % 2 = 0 then j+1 else j) ∧
      depth (returnTarget hr hj) = (if r % 2 = 0 then j else j+1) := by
  simp only [depth,returnSource,returnTarget,index_node,edge_node,slot]
  by_cases h : r % 2 = 0
  · rw [mark_left h] at hj
    simp only [ite_eq_left h]
    split_ifs <;> omega
  · simp only [ite_eq_right h]
    split_ifs <;> omega

theorem half_le_mark (r : ℕ) : r/2 ≤ halfMark r := by unfold halfMark; omega

namespace Plan

variable (P : Plan m B L N w v)

theorem extra_count (j : ℕ) : w j + P.extra j ≤ v j := by
  by_cases h : j < 4*L
  · exact (P.extra_eq h).le
  · simpa only [extra, ite_eq_right h, add_zero] using P.lo j

theorem scatter_count (hj : j < w k) : scatter (w k) (P.extra k) j < v k :=
  (scatter_lt hj _).trans_le (P.extra_count k)

theorem scatter_middle (j k : ℕ) :
    j = scatter (w k) (P.extra k) j ∨
      w k ≤ 3*j ∧ w k ≤ 3*scatter (w k) (P.extra k) j := by
  have := P.long k
  have := scatter_shift (w k) (P.extra k) j
  omega

/-- Both orientations use exactly the same shift in cut indexing. -/
theorem scatter_slot (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    P.pos (r/2) (slot w r j) =
      slot v r (scatter (w (halfMark r)) (P.extra (halfMark r)) j) := by
  have he := P.extra_eq hr
  by_cases h : r % 2 = 0
  · rw [mark_left h] at hj ⊢
    simp only [slot,ite_eq_left h]
    rw [P.pos_left (by omega)]
    unfold leftSlot scatter
    split_ifs <;> omega
  · rw [mark_right h] at hj ⊢
    simp only [slot,ite_eq_right h]
    rw [P.pos_right (by omega)]
    unfold rightSlot scatter
    split_ifs <;> omega

include P in
theorem returnEdge (hr : r/2 < 4*L) : r/2 < 4*N :=
  hr.trans_le (Nat.mul_le_mul_left _ P.upto)

theorem source_embed (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    P.embed (returnSource hr hj) = returnSource (P.returnEdge hr) (P.scatter_count hj) :=
  node_ext rfl (P.scatter_slot hr hj)

theorem matched_target (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    P.walk (return_step hr hj) 0 (Nat.zero_le _) =
      returnTarget (P.returnEdge hr) (P.scatter_count hj) := by
  refine node_ext rfl ?_
  rw [P.index_walk,add_zero,P.source_embed,source_slot,target_slot]

theorem clock_return (hr : r/2 < 4*L) (hj : j < w (halfMark r)) :
    P.clock (offset w (r/2) + slot w r j) =
      offset v (r/2) + slot v r (scatter (w (halfMark r)) (P.extra (halfMark r)) j) := by
  have h := P.clock_stamp (returnSource hr hj)
  rw [P.source_embed] at h
  exact h

/-- In the shorter table, the return keeps its original cut index.
This holds even when the opposite half of its edge is lengthened. -/
theorem scatter_id (hk : v k = w k) (j : ℕ) :
    scatter (w k) (P.extra k) j = j := by
  have : P.extra k = 0 := by simp [extra,hk]
  simp [scatter,this]

end Plan

end Kirchhoff.Gevrey.Aligned
