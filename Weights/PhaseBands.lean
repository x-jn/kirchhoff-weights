module

public import Kirchhoff.Cascade.Bands

@[expose] public section

/-!
# Passive bands at an arbitrary edge cutoff

A path to the middle of mark M contains exactly the edges below M.
A test can already be needed for a label outside the current active
alphabet. We keep these labels in the test set. The two endpoint
half-indices agree with the convention in Cascade.Bands.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Letter Finset

/-- The number of increments allowed beyond the minimum outgoing wait. -/
def width (K : ℕ) : ℕ := 4 * K + 6

/-- Passive edges retained up to the middle of M, with no cutoff on the label. -/
def retained (K M : ℕ) (i : Label) : Finset ℕ := bands K i ∩ range M

/-- A pair of consecutive hyperbolic marks in a single passive band.
All edges from the first mark up to the second are required. -/
structure MarkTest (K : ℕ) (H : Label → ℕ → Prop) (i : Label) (a b : ℕ) : Prop where
  lt : a < b
  edges : ∀ m, a ≤ m → m < b → m ∈ bands K i
  left : H i a
  right : H i b
  between : ∀ m, a < m → m < b → ¬ H i m

variable {K M N a b m : ℕ} {i : Label} {H : Label → ℕ → Prop}

theorem mem_retained :
    m ∈ retained K M i ↔ m ∈ bands K i ∧ m < M := by
  rw [retained, mem_inter, mem_range]

theorem retained_mono (h : M ≤ N) : retained K M i ⊆ retained K N i := by
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_retained.mp hj
  exact mem_retained.mpr ⟨hj, hj'.trans_le h⟩

theorem retained_generation (hi : i.1 ≤ N) :
    retained K (4*N) i = trimBands K N i :=
  (trim_eq_inter K N hi).symm

/-- At the inner end of a completed past band all of its edges are present. -/
theorem past_retained (h : introEdge i ≤ M) : pastBand K i ⊆ retained K M i := by
  intro j hj
  exact mem_retained.mpr ⟨mem_union_left _ hj,
    ((mem_Ico.mp (show j ∈ Ico (4 * (i.1 - K)) (introEdge i) from hj)).2).trans_le h⟩

/-- Future bands can terminate at any middle, including that of removal. -/
theorem future_retained :
    futureBand K (i.1 + K + 1) i ∩ range M =
      Ico (removeEdge i + 1) (min (4*(i.1 + K + 1)) M) := by
  ext j
  simp only [futureBand, min_self, mem_inter, mem_Ico, mem_range, lt_min_iff, and_assoc]

/-- Marks may be left or right endpoints. At a generation change a right
endpoint may be one extra generation away from the label. -/
def atMark (K m : ℕ) (i : Label) : Prop :=
  m ∈ bands K i ∨ (0 < m ∧ m - 1 ∈ bands K i)

theorem near_of_atMark (h : atMark K m i) : WithinBand (K+1) i m := by
  unfold atMark at h
  simp only [mem_bands_iff, WithinBand] at h
  unfold WithinBand
  omega

open scoped Classical in
def labelsAtMark (K m : ℕ) : Finset Label :=
  (testCandidates (K+1) m).filter (atMark K m)

theorem mem_labelsAtMark : i ∈ labelsAtMark K m ↔ atMark K m i := by
  classical
  rw [labelsAtMark, mem_filter, mem_candidates]
  exact and_iff_right_of_imp near_of_atMark

theorem labelsAtMark_card (K m : ℕ) : (labelsAtMark K m).card ≤ width K := by
  classical
  unfold labelsAtMark
  exact (card_filter_le _ _).trans
    ((candidates_card_le (K+1) m).trans (by unfold width; omega))

/-- Translation between cuts in the paper and the two adjacent half-indices
at the ends of the interval. -/
theorem markTest_iff_gap :
    MarkTest K H i a b ↔ Gap (bands K) H i (2*a) (2*b-1) := by
  constructor
  · intro t
    have h := t.lt
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro r hr hs
      exact t.edges (r/2) (by omega) (by omega)
    · rw [show halfMark (2*a) = a by unfold halfMark; omega]
      exact t.left
    · rw [show halfMark (2*b-1) = b by unfold halfMark; omega]
      exact t.right
    · intro r hr hs
      exact t.between (halfMark r) (by unfold halfMark; omega) (by unfold halfMark; omega)
  · intro g
    have h := g.lt
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro j hj hk
      have hg := g.covered (2*j) (by omega) (by omega)
      rwa [show 2*j/2 = j by omega] at hg
    · simpa only [show halfMark (2*a) = a by unfold halfMark; omega] using g.left
    · simpa only [show halfMark (2*b-1) = b by unfold halfMark; omega] using g.right
    · intro j hj hk
      have hg := g.between (2*j) (by omega) (by omega)
      rwa [show halfMark (2*j) = j by unfold halfMark; omega] at hg

theorem retained_gap_iff :
    Gap (retained K M) H i (2*a) (2*b-1) ↔ MarkTest K H i a b ∧ b ≤ M := by
  rw [markTest_iff_gap]
  constructor
  · intro g
    have h := g.lt
    have hw := (mem_retained.mp (g.covered _ g.lt.le le_rfl)).2
    exact ⟨g.mono (fun _ hj => (mem_retained.mp hj).1), by omega⟩
  · rintro ⟨g,h⟩
    exact ⟨g.lt, fun j hj hk => mem_retained.mpr
      ⟨g.covered j hj hk, by have := g.lt; omega⟩, g.left, g.right, g.between⟩

theorem MarkTest.unique {a' : ℕ} (t : MarkTest K H i a b)
    (t' : MarkTest K H i a' b) : a = a' := by
  rcases lt_trichotomy a a' with h|h|h
  · exact (t.between _ h t'.lt t'.left).elim
  · exact h
  · exact (t'.between _ h t.lt t.left).elim

theorem MarkTest.last_edge (t : MarkTest K H i a (M+1)) : M ∈ bands K i :=
  t.edges _ (Nat.le_of_lt_succ t.lt) (Nat.lt_succ_self M)

/-- Adjacent hyperbolic marks are tested by the flight alone. -/
theorem adjacent_iff :
    MarkTest K H i M (M+1) ↔ M ∈ bands K i ∧ H i M ∧ H i (M+1) := by
  constructor
  · intro t
    exact ⟨t.last_edge,t.left,t.right⟩
  · rintro ⟨h,hl,hr⟩
    refine ⟨by omega, ?_, hl, hr, ?_⟩
    · intro j hj hk
      rwa [show j = M by omega]
    · intro j hj hk
      omega

/-- The nonadjacent tests becoming visible on the next edge are precisely
the waiting tests at the new outgoing half, without restricting the label. -/
theorem waiting_iff :
    (i, 2*a, 2*M+1) ∈ waitingTests K H M ↔
      MarkTest K H i a (M+1) ∧ a < M := by
  rw [mem_waitingTests, markTest_iff_gap,
    show 2*(M+1)-1 = 2*M+1 by omega]
  constructor
  · intro t
    have h : Inside (2*a) (2*M+1) M := t.inside
    unfold Inside at h
    exact ⟨t.toGap, by omega⟩
  · rintro ⟨g,h⟩
    have ht := g.test_of_nonadjacent (by omega)
    rwa [show (2*M+1)/2 = M by omega] at ht

theorem MarkTest.last_elliptic (t : MarkTest K H i a (M+1)) (ha : a < M) :
    ¬H i M := t.between _ ha (by omega)

open scoped Classical in
/-- Left endpoints and labels of every new test, including flights. -/
def fresh (K M : ℕ) (H : Label → ℕ → Prop) : Finset (Label × ℕ) :=
  (testCandidates K M ×ˢ range (M+1)).filter fun p => MarkTest K H p.1 p.2 (M+1)

theorem mem_fresh {p : Label × ℕ} :
    p ∈ fresh K M H ↔ MarkTest K H p.1 p.2 (M+1) := by
  classical
  rw [fresh, mem_filter, mem_product, mem_range, mem_candidates]
  exact and_iff_right_of_imp fun t => ⟨((mem_bands_iff ..).mp t.last_edge).1, t.lt⟩

theorem fresh_card (K M : ℕ) (H : Label → ℕ → Prop) :
    (fresh K M H).card ≤ 2*(2*K+1) := by
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (candidates_card_le K M)
  · intro p hp
    exact (mem_candidates ..).mpr
      ((mem_bands_iff ..).mp (mem_fresh.mp hp).last_edge).1
  · rintro ⟨i,a⟩ ht ⟨j,b⟩ hu he
    change i = j at he
    subst j
    exact Prod.ext rfl ((mem_fresh.mp ht).unique (mem_fresh.mp hu))

/-- New tests whose size depends on the choice of the outgoing half. -/
def rotating (K M : ℕ) (H : Label → ℕ → Prop) : Finset (Label × ℕ) :=
  (fresh K M H).filter (fun p => p.2 < M)

theorem mem_rotating {p : Label × ℕ} :
    p ∈ rotating K M H ↔ MarkTest K H p.1 p.2 (M+1) ∧ p.2 < M := by
  rw [rotating, mem_filter, mem_fresh]

theorem rotating_card (K M : ℕ) (H : Label → ℕ → Prop) :
    (rotating K M H).card ≤ width K := by
  unfold rotating
  exact (card_filter_le _ _).trans ((fresh_card ..).trans (by unfold width; omega))

/-- The entire incoming half at 4l−4 belongs to the previous edge.
The case K=1 must be excluded for the F labels. -/
theorem long_incoming {l : ℕ} (hK : 2 ≤ K) (hl : 2 ≤ l) (d : Letter) :
    4*l-5 ∈ pastBand K (l,d) ∧ 4*l-5+1 = 4*l-4 := by
  cases d <;> simp only [pastBand, introEdge, mem_Ico] <;> omega

/-- G is still passive on the whole edge beginning at the long mark,
including edge zero for G₁. -/
theorem long_outgoing_G {l : ℕ} (hK : 1 ≤ K) (hl : 1 ≤ l) :
    4*l-4 ∈ pastBand K (l,G) := by
  simp only [past_G, mem_Ico]
  omega

/-- An incoming or outgoing long half is available even at the initial
cutoff, except for the single introduced label F₁. -/
theorem long_half (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hne : i ≠ (1,F)) :
    (∃ j ∈ pastBand K i, j+1 = 4*i.1-4) ∨ 4*i.1-4 ∈ pastBand K i := by
  obtain ⟨l,d⟩ := i
  change 1 ≤ l at hi
  cases d with
  | F =>
    have hl : 2 ≤ l := by
      by_contra hall
      exact hne (Prod.ext (show l = 1 by omega) rfl)
    exact Or.inl ⟨_, long_incoming hK hl F⟩
  | G => exact Or.inr (long_outgoing_G (by omega) hi)

theorem empty_past_iff (hK : 2 ≤ K) :
    pastBand K i = ∅ ↔ i.1 = 0 ∨ i = (1,F) := by
  rw [past_empty_iff (show 0 < K by omega)]
  obtain ⟨l,d⟩ := i
  cases d <;> simp [show K ≠ 1 by omega]

end Kirchhoff.Weights.Phase
