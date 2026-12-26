module

public import Kirchhoff.Cascade.BandTransport
public import Kirchhoff.Cascade.TrialBand

@[expose] public section

/-!
# Transfer errors indexed by physical cells

The reference chronological list starts on the outgoing piece, followed
by the central flight, then the incoming piece. A trial is indexed by the
absolute stamp of each cell. The sum of transfer errors on an oriented
band is the sum of the cell errors on its chronological edges. Reversing
a future band preserves this sum, even for a band ending at the last cut.
-/

noncomputable section

namespace Kirchhoff.Cascade.BandTransport

open scoped Classical
open Finset Directions HalfStay
open Trial (Transfer factors offset length inward)

variable {p : Route} {w : ℕ → ℕ} {K N : ℕ} {i : Label} {d : BandSide}

/-- The chronological transfer at cell j of edge m. -/
def cell (p : Route) (w : ℕ → ℕ) (i : Label) (m j : ℕ) : Op :=
  if j < w m then adjugate (p.A i (2*m) (w m - (j+1)))
  else if j = w m then p.flight i m else p.A i (2*m+1) (j-(w m+1))

def edgeArcs (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) : Arcs :=
  (half p w i (2*m)).append (half p w i (2*m+1))

theorem even_half (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    half p w i (2*m) =
      (returns p w i (2*m)).reverse.append (.single (p.flight i m)) := by
  rw [half, ite_eq_left (by omega), show 2*m/2 = m by omega]

theorem odd_half (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    half p w i (2*m+1) = returns p w i (2*m+1) := by
  rw [half, ite_eq_right (by omega)]

theorem count_even_half (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    (half p w i (2*m)).count = w m + 1 := by
  rw [count_half, ite_eq_left (by omega), show halfMark (2*m) = m by unfold halfMark; omega]

theorem count_odd_half (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    (half p w i (2*m+1)).count = w (m+1) := by
  rw [count_half, ite_eq_right (by omega),
    show halfMark (2*m+1) = m+1 by unfold halfMark; omega, Nat.add_zero]

theorem count_edge (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    (edgeArcs p w i m).count = length w m := by
  simp only [edgeArcs, Arcs.append, count_even_half, count_odd_half, length]

theorem edge_T (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    (edgeArcs p w i m).T = cell p w i m := by
  funext j
  simp only [edgeArcs, Arcs.append, Arcs.splice, even_half, odd_half,
    Arcs.reverse, Arcs.single, returns, reversed, show halfMark (2*m) = m by unfold halfMark; omega,
    cell]
  split_ifs <;> first | rfl | omega


/-- Total error on a consecutive group of physical cells. -/
def error (A : ℕ → Transfer) (u : ℕ) (a : Arcs) : ℝ :=
  ∑ j ∈ range a.count, ‖factors A u j - a.T j‖

theorem error_append (A : ℕ → Transfer) (u : ℕ) (a b : Arcs) :
    error A u (a.append b) = error A u a + error A (u+a.count) b := by
  simp only [error, Arcs.append, sum_range_add]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j hj => ?_
    rw [Arcs.splice, ite_eq_left (mem_range.mp hj)]
  · refine sum_congr rfl fun j hj => ?_
    rw [Arcs.splice, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    simp only [factors, Nat.add_assoc]

theorem error_edge (A : ℕ → Transfer) (p : Route) (w : ℕ → ℕ) (i : Label) (m : ℕ) :
    error A (offset w m) (edgeArcs p w i m) =
      ∑ j ∈ range (length w m), ‖factors A (offset w m) j - cell p w i m j‖ := by
  rw [error, count_edge, edge_T]


theorem offset_add_count (p : Route) (w : ℕ → ℕ) (i : Label) (r k : ℕ) :
    offset w r + (Arcs.collect (half p w i) (2*r) (2*k)).count = offset w (r+k) := by
  rw [count_edges, offset, offset, sum_range_add]
  rfl

theorem error_edges (A : ℕ → Transfer) (p : Route) (w : ℕ → ℕ) (i : Label) (r k : ℕ) :
    error A (offset w r) (Arcs.collect (half p w i) (2*r) (2*k)) =
      ∑ t ∈ range k, ∑ j ∈ range (length w (r+t)),
        ‖factors A (offset w (r+t)) j - cell p w i (r+t) j‖ := by
  induction k with
  | zero => simp [Arcs.collect, Arcs.empty, error]
  | succ k ih =>
    rw [sum_range_succ, show 2*(k+1) = 2*k+1+1 by omega, Arcs.collect, Arcs.collect,
      error_append, error_append, ih, offset_add_count, ← error_edge A p w i (r+k),
      edgeArcs, error_append]
    rw [show 2*r+(2*k+1) = 2*(r+k)+1 by omega, show 2*r+2*k = 2*(r+k) by omega,
      Arcs.append, ← Nat.add_assoc, offset_add_count, add_assoc]


/-- Index of the outer mark, with the terminal cutoff on the future side. -/
def outer (K N : ℕ) (i : Label) : BandSide → ℕ
  | .past => 4*(i.1-K)
  | .future => 4*min N (i.1+K+1)

theorem error_forward (A : ℕ → Transfer) (p : Route) (w : ℕ → ℕ) (i : Label) (r s : ℕ) :
    let a := Arcs.collect (half p w i) (2*r) (2*(s-r))
    ∑ j ∈ range a.count, ‖inward A (offset w r) (offset w s) j - a.T j‖ =
      error A (offset w r) a := by
  dsimp only
  by_cases h : r ≤ s
  · rw [inward, ite_eq_left ((Trial.offset_strictMono w).monotone h)]
    rfl
  · simp [show s-r = 0 by omega, Arcs.collect, Arcs.empty, error]

theorem error_backward (A : ℕ → Transfer) (p : Route) (w : ℕ → ℕ) (i : Label) (r s : ℕ) :
    let a := Arcs.collect (half p w i) (2*r) (2*(s-r))
    ∑ j ∈ range a.reverse.count, ‖inward A (offset w s) (offset w r) j - a.reverse.T j‖ =
      error A (offset w r) a := by
  dsimp only
  by_cases h : r < s
  · have he := offset_add_count p w i r (s-r)
    rw [Nat.add_sub_of_le h.le] at he
    have hu : offset w s - offset w r =
        (Arcs.collect (half p w i) (2*r) (2*(s-r))).count := by omega
    rw [inward, ite_eq_right (not_le_of_gt (Trial.offset_strictMono w h)), hu]
    exact reversed_total_error _ _ _
  · simp [show s-r = 0 by omega, Arcs.collect, Arcs.empty, error, Arcs.reverse]

/-- The same chronological cell estimates handle both orientations, with
no factor lost in reversing the future band. -/
theorem error_band (p : Route) (w : ℕ → ℕ) (K N : ℕ) (i : Label) (d : BandSide)
    (A : ℕ → Transfer) :
    let a := band p w K N i d
    ∑ j ∈ range a.count,
      ‖inward A (offset w (outer K N i d)) (offset w (endpointMark i d)) j - a.T j‖ =
      ∑ m ∈ (match d with | .past => pastBand K i | .future => futureBand K N i),
        ∑ j ∈ range (length w m), ‖factors A (offset w m) j - cell p w i m j‖ := by
  cases d with
  | past =>
    simp only [band, chronological, outer, endpointMark, BandLimit.Model.first,
      BandLimit.Model.size, pastBand, Nat.card_Ico, sum_Ico_eq_sum_range]
    rw [error_forward, error_edges]
  | future =>
    simp only [band, chronological, outer, endpointMark, BandLimit.Model.first,
      BandLimit.Model.size, futureBand, Nat.card_Ico, sum_Ico_eq_sum_range]
    rw [error_backward, error_edges]


end Kirchhoff.Cascade.BandTransport

/-! ## Boundary bands and joins in physical cells -/

namespace Kirchhoff.Cascade.BandTransport.Boundary

open Letter Directions HalfStay BandLimit
variable (p : Route) (w : ℕ → ℕ) (K N : ℕ)

/-- The passive path before the first F switch has no cells. -/
theorem first_F :
    let a := band p w K N (1,F) .past
    a.count = 0 ∧ a.transfer = 1 ∧ a.weight = 1 ∧
    ∀ e : Plane, ‖e‖ = 1 → axis a.transfer e = e := by
  have ha : band p w K N (1,F) .past = Arcs.empty := by
    simp [band, chronological, Model.size, past_F_one, Arcs.collect]
  dsimp only
  rw [ha, Arcs.transfer_empty, Arcs.weight_empty]
  exact ⟨rfl, rfl, rfl, fun _ he => (empty_band he).2.1⟩

/-- Its prescribed direction is exactly the expanding eigenline. -/
theorem first_F_eigen {U : Op} (hd : U.det = 1) (ht : 2 < |Elliptic.tr U|) :
    let a := band p w K N (1,F) .past
    ∃ (b : ℝ) (e : Plane), 1 < |b| ∧ ‖e‖ = 1 ∧
      ∀ x, x ∈ line a.transfer e ↔ U x = b • x := by
  obtain ⟨b,e,_,hb,_,he,_,_,_,hu,_⟩ := empty_directions hd ht
  dsimp only
  rw [(first_F p w K N).2.1]
  exact ⟨b, e, hb, he, hu⟩

/-- Truncating at the label's own generation leaves an empty future path.
Its prescribed direction is exactly the contracting eigenline. -/
theorem terminal_future (d : Letter) {U : Op} (hd : U.det = 1) (ht : 2 < |Elliptic.tr U|) :
    let a := band p w K N (N,d) .future
    a.count = 0 ∧ a.transfer = 1 ∧ a.weight = 1 ∧
    ∃ (b : ℝ) (e : Plane), |b| < 1 ∧ ‖e‖ = 1 ∧
      ∀ x, x ∈ line a.transfer e ↔ U x = b • x := by
  have ha : band p w K N (N,d) .future = Arcs.empty.reverse := by
    have ht : futureBand K N (N,d) = ∅ := (future_empty_iff K N _).mpr le_rfl
    simp [band, chronological, Model.size, ht, Arcs.collect]
  obtain ⟨b,_,e,_,hb,_,he,_,_,_,hu⟩ := empty_directions hd ht
  dsimp only
  rw [ha, Arcs.transfer_reverse, Arcs.transfer_empty, adjugate_one,
    Arcs.weight_reverse, Arcs.weight_empty]
  exact ⟨rfl, rfl, rfl, b⁻¹, e, hb, he, hu⟩

/-- The last G switch leaves one edge. Reverse the transfer, keeping the
same positive divisor for both of its half-stays. -/
theorem last_G (h : 0 < N) :
    let a := band p w K N (N-1,G) .future
    let b := edgeArcs p w (N-1,G) (4*N-1)
    a.count = w (4*N-1) + 1 + w (4*N) ∧ a.transfer = adjugate b.transfer ∧
      a.weight = b.weight := by
  have hm : removeEdge (N-1,G) + 1 = 4*N-1 := by simp [removeEdge]; omega
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [count_band]
    simp [future_G_last K N h, show 4*N-1+1 = 4*N by omega]
  · simp [band, chronological, Model.first, Model.size, future_G_last K N h, hm,
      Arcs.collect, edgeArcs]

/-- Both endpoint cases occur already with one generation. -/
theorem one_generation :
    let a := band p w K 1 (1,F) .past
    let b := band p w K 1 (0,G) .future
    a.count = 0 ∧ b.count = w 3 + 1 + w 4 ∧
    b.transfer = adjugate (edgeArcs p w (0,G) 3).transfer ∧
    b.weight = (edgeArcs p w (0,G) 3).weight :=
  ⟨(first_F p w K 1).1, last_G p w K 1 (by decide)⟩

/-- One and the same wait occurs on both sides of a generation boundary. -/
theorem crossing (j : ℕ) :
    activeAt (4*j+3) = {(j+1,F),(j+1,G)} ∧
    activeAt (4*(j+1)) = insert (j+2,F) (activeAt (4*j+3)) ∧
    halfMark (2*(4*j+3)+1) = halfMark (2*(4*(j+1))) ∧
    w (halfMark (2*(4*j+3)+1)) = w (4*(j+1)) := by
  have ha : activeAt (4*j+3) = supportAt (4*(j+1)) := by
    rw [activeAt, (support_join j).2, (support_join j).1, Finset.union_self]
  rw [ha, active_F_switch, support_start]
  simp only [halfMark, show (2*(4*j+3)+1+1)/2 = 4*(j+1) by omega,
    show (2*(4*(j+1))+1)/2 = 4*(j+1) by omega, and_self]

end Kirchhoff.Cascade.BandTransport.Boundary
