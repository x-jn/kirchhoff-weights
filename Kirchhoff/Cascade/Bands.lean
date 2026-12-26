module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The four-edge itinerary

Edges and marks have zero-based chronological indices. Edge `m` runs from mark
`m` to mark `m + 1`, including the edge which ends a generation. The two
half-stays of this edge are numbered `2*m` and `2*m+1`. In particular, cutting
at a complete generation drops a suffix even for a band traversed in reverse.

This file separates the finite combinatorics of the waiting tests from any
analytic criterion for classifying a passive period matrix as hyperbolic.
-/

namespace Kirchhoff.Cascade

open Finset

/-- The two families of oscillators. -/
inductive Letter where
  | F
  | G
  deriving DecidableEq, Repr

open Letter

instance : Fintype Letter := ⟨{F, G}, by intro d; cases d <;> simp⟩

@[simp] theorem card_letter : Fintype.card Letter = 2 := by
  change ({F, G} : Finset Letter).card = 2
  simp

/-- A mode is specified by a generation and one of the two families. -/
abbrev Label := ℕ × Letter

/-- The common marked support. The changes occur after edges `4*j` and `4*j+2`. -/
def supportAt (m : ℕ) : Finset Label :=
  {((m + 3) / 4, F), ((m + 1) / 4, G)}

/-- All labels used in the active subsystem on the edge. -/
def activeAt (m : ℕ) : Finset Label := supportAt m ∪ supportAt (m + 1)

/-- Edge introducing a label. Labels of generation zero are already present at mark zero.
For those labels we use zero so the passive prefix is empty. -/
def introEdge (i : Label) : ℕ :=
  4 * i.1 - match i.2 with
    | F => 4
    | G => 2

/-- Edge removing a label. -/
def removeEdge (i : Label) : ℕ :=
  4 * i.1 + match i.2 with
    | F => 0
    | G => 2

theorem support_start (j : ℕ) : supportAt (4 * j) = {(j, F), (j, G)} := by
  unfold supportAt
  rw [show (4 * j + 3) / 4 = j by omega, show (4 * j + 1) / 4 = j by omega]

theorem support_after_F (j : ℕ) :
    supportAt (4 * j + 1) = {(j + 1, F), (j, G)} := by
  unfold supportAt
  rw [show (4 * j + 1 + 3) / 4 = j + 1 by omega, show (4 * j + 1 + 1) / 4 = j by omega]

theorem support_middle (j : ℕ) :
    supportAt (4 * j + 2) = {(j + 1, F), (j, G)} := by
  unfold supportAt
  rw [show (4 * j + 2 + 3) / 4 = j + 1 by omega, show (4 * j + 2 + 1) / 4 = j by omega]

theorem support_after_G (j : ℕ) :
    supportAt (4 * j + 3) = {(j + 1, F), (j + 1, G)} := by
  unfold supportAt
  rw [show (4 * j + 3 + 3) / 4 = j + 1 by omega, show (4 * j + 3 + 1) / 4 = j + 1 by omega]

/-- The final planar edge already uses the next generation's marked pair. -/
theorem support_join (j : ℕ) :
    supportAt (4 * j + 3) = supportAt (4 * (j + 1)) ∧
    4 * j + 3 + 1 = 4 * (j + 1) := by
  rw [support_after_G, support_start]
  exact ⟨rfl, by omega⟩

theorem support_card (m : ℕ) : (supportAt m).card = 2 := by
  simp [supportAt]

theorem intro_le_remove (i : Label) : introEdge i ≤ removeEdge i := by
  obtain ⟨l, d⟩ := i
  exact (Nat.sub_le (4*l) _).trans (Nat.le_add_right _ _)

theorem intro_next (l : ℕ) (d : Letter) :
    introEdge (l + 1, d) = removeEdge (l, d) := by
  cases d <;> simp [introEdge, removeEdge] <;> omega

theorem mem_support_iff (i : Label) (m : ℕ) :
    i ∈ supportAt m ↔ (i.1 = 0 ∨ introEdge i < m) ∧ m ≤ removeEdge i := by
  obtain ⟨l, d⟩ := i
  cases d <;> simp [supportAt, introEdge, removeEdge] <;> omega

/-- A label is active on precisely one interval of edges, including the switches. -/
theorem mem_active_iff (i : Label) (m : ℕ) :
    i ∈ activeAt m ↔ introEdge i ≤ m ∧ m ≤ removeEdge i := by
  rw [activeAt, mem_union, mem_support_iff, mem_support_iff]
  obtain ⟨l, d⟩ := i
  cases d <;> simp [introEdge, removeEdge] <;> omega

theorem mem_active_generation {i : Label} {m : ℕ} (h : i ∈ activeAt m) :
    i.1 = m / 4 ∨ i.1 = m / 4 + 1 := by
  rw [mem_active_iff] at h
  obtain ⟨l, d⟩ := i
  cases d <;> simp [introEdge, removeEdge] at h ⊢ <;> omega

theorem active_retained {i : Label} {N m : ℕ} (h : i ∈ activeAt m) (hm : m < 4 * N) :
    i.1 ≤ N := by
  have := mem_active_generation h
  omega

theorem first_external {i : Label} (hi : 0 < i.1) :
    i ∉ supportAt (introEdge i) ∧ i ∈ supportAt (introEdge i + 1) := by
  rw [mem_support_iff, mem_support_iff]
  obtain ⟨l, d⟩ := i
  cases d <;> simp [introEdge, removeEdge] at hi ⊢ <;> omega

theorem last_external (i : Label) :
    i ∈ supportAt (removeEdge i) ∧ i ∉ supportAt (removeEdge i + 1) := by
  rw [mem_support_iff, mem_support_iff]
  obtain ⟨l, d⟩ := i
  cases d <;> simp [introEdge, removeEdge] <;> omega

/-- Coordinates at the shared mark on an adjacent edge are passive if external
on the given switch. The guard omits the nonexistent incoming edge at zero. -/
theorem external_predecessor {i : Label} (hi : 0 < introEdge i) :
    i ∉ activeAt (introEdge i - 1) := by
  rw [mem_active_iff]
  omega

theorem external_successor (i : Label) : i ∉ activeAt (removeEdge i + 1) := by
  rw [mem_active_iff]
  omega

/-- Distance in generation indices at most `K`. -/
def WithinBand (K : ℕ) (i : Label) (m : ℕ) : Prop :=
  i.1 ≤ m / 4 + K ∧ m / 4 ≤ i.1 + K

/-- Past edges, always written in chronological order. -/
def pastBand (K : ℕ) (i : Label) : Finset ℕ :=
  Ico (4 * (i.1 - K)) (introEdge i)

/-- Future edges, written in chronological order before reversing transport. -/
def futureBand (K N : ℕ) (i : Label) : Finset ℕ :=
  Ico (removeEdge i + 1) (4 * min N (i.1 + K + 1))

/-- Both bands before imposing the terminal cut. -/
def bands (K : ℕ) (i : Label) : Finset ℕ :=
  pastBand K i ∪ futureBand K (i.1 + K + 1) i

/-- The truncated bands, with no slots for labels beyond the final pair. -/
def trimBands (K N : ℕ) (i : Label) : Finset ℕ :=
  if i.1 ≤ N then pastBand K i ∪ futureBand K N i else ∅

theorem past_F (K l : ℕ) :
    pastBand K (l, F) = Ico (4 * (l - K)) (4 * l - 4) := rfl

theorem past_G (K l : ℕ) :
    pastBand K (l, G) = Ico (4 * (l - K)) (4 * l - 2) := rfl

theorem future_F (K N l : ℕ) :
    futureBand K N (l, F) = Ico (4 * l + 1) (4 * min N (l + K + 1)) := rfl

theorem future_G (K N l : ℕ) :
    futureBand K N (l, G) = Ico (4 * l + 3) (4 * min N (l + K + 1)) := rfl

theorem mem_past_iff (K : ℕ) (i : Label) (m : ℕ) :
    m ∈ pastBand K i ↔ WithinBand K i m ∧ m < introEdge i := by
  rw [pastBand, mem_Ico, WithinBand]
  have h : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
  omega

theorem mem_future_iff (K N : ℕ) (i : Label) (m : ℕ) :
    m ∈ futureBand K N i ↔ WithinBand K i m ∧ removeEdge i < m ∧ m < 4 * N := by
  rw [futureBand, mem_Ico, WithinBand]
  have h : 4 * i.1 ≤ removeEdge i := Nat.le_add_right _ _
  omega

theorem past_before_future {K N m n : ℕ} {i : Label}
    (hm : m ∈ pastBand K i) (hn : n ∈ futureBand K N i) : m < n := by
  have := (mem_past_iff ..).mp hm
  have := (mem_future_iff ..).mp hn
  have := intro_le_remove i
  omega

theorem bands_disjoint (K N : ℕ) (i : Label) :
    Disjoint (pastBand K i) (futureBand K N i) :=
  disjoint_left.mpr fun _ hm hn => lt_irrefl _ (past_before_future hm hn)

theorem mem_bands_iff (K : ℕ) (i : Label) (m : ℕ) :
    m ∈ bands K i ↔ WithinBand K i m ∧ i ∉ activeAt m := by
  rw [bands, mem_union, mem_past_iff, mem_future_iff, mem_active_iff, WithinBand]
  omega

theorem mem_trim_iff (K N : ℕ) (i : Label) (m : ℕ) :
    m ∈ trimBands K N i ↔ i.1 ≤ N ∧ m < 4 * N ∧ m ∈ bands K i := by
  by_cases hi : i.1 ≤ N
  · rw [trimBands, ite_eq_left hi, mem_union, mem_past_iff, mem_future_iff, mem_bands_iff,
      mem_active_iff, WithinBand]
    have h : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
    omega
  · simp [trimBands, hi]

theorem trim_eq_inter (K N : ℕ) {i : Label} (hi : i.1 ≤ N) :
    trimBands K N i = bands K i ∩ range (4 * N) := by
  ext m
  rw [mem_trim_iff, mem_inter, mem_range]
  simp [hi, and_comm]

theorem mem_trim_mono {K N M m : ℕ} {i : Label} (h : m ∈ trimBands K N i) (hNM : N ≤ M) :
    m ∈ trimBands K M i := by
  rw [mem_trim_iff] at h ⊢
  exact ⟨h.1.trans hNM, by omega, h.2.2⟩

theorem trim_complete (K N : ℕ) {i : Label} (h : i.1 + K + 1 ≤ N) :
    trimBands K N i = bands K i := by
  unfold trimBands bands futureBand
  rw [ite_eq_left (by omega), min_eq_right h, min_self]


/-! ## Boundary cases and uniform lengths -/

theorem past_card (K : ℕ) (i : Label) :
    (pastBand K i).card = introEdge i - 4 * (i.1 - K) := Nat.card_Ico ..

theorem future_card (K N : ℕ) (i : Label) :
    (futureBand K N i).card = 4 * min N (i.1 + K + 1) - (removeEdge i + 1) :=
  Nat.card_Ico ..

theorem past_card_le (K : ℕ) (i : Label) : (pastBand K i).card ≤ 4 * K := by
  rw [past_card]
  have h : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
  omega

theorem future_card_le (K N : ℕ) (i : Label) : (futureBand K N i).card ≤ 4 * K + 3 := by
  rw [future_card]
  have h : 4 * i.1 ≤ removeEdge i := Nat.le_add_right _ _
  omega

theorem past_empty_iff {K : ℕ} (hK : 0 < K) (i : Label) :
    pastBand K i = ∅ ↔ i.1 = 0 ∨ i.2 = F ∧ (i.1 = 1 ∨ K = 1) := by
  rw [← card_eq_zero, past_card]
  obtain ⟨l, d⟩ := i
  cases d <;> simp [introEdge] <;> omega

theorem future_empty_iff (K N : ℕ) (i : Label) :
    futureBand K N i = ∅ ↔ N ≤ i.1 := by
  rw [← card_eq_zero, future_card]
  obtain ⟨l, d⟩ := i
  cases d <;> simp [removeEdge] <;> omega

theorem past_F_one (K : ℕ) : pastBand K (1, F) = ∅ := by
  rw [← card_eq_zero, past_card]
  simp [introEdge]

theorem future_G_last (K N : ℕ) (hN : 0 < N) :
    futureBand K N (N - 1, G) = {4 * N - 1} := by
  ext m
  rw [future_G, mem_Ico, mem_singleton]
  omega

theorem one_generation (K : ℕ) (hK : 0 < K) :
    trimBands K 1 (0, F) = {1, 2, 3} ∧ trimBands K 1 (0, G) = {3} ∧
    trimBands K 1 (1, F) = ∅ ∧ trimBands K 1 (1, G) = {0, 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m <;>
    simp [mem_trim_iff, mem_bands_iff, WithinBand, mem_active_iff, introEdge, removeEdge] <;> omega

/-- The last edge before introduction, whenever the past band is nonempty. -/
theorem past_inner {K : ℕ} {i : Label} (h : (pastBand K i).Nonempty) :
    introEdge i - 1 ∈ pastBand K i ∧ (introEdge i - 1) + 1 = introEdge i := by
  obtain ⟨m, hm⟩ := h
  rw [pastBand, mem_Ico] at hm ⊢
  omega

/-- The first edge after removal, whenever the future band is nonempty. -/
theorem future_inner {K N : ℕ} {i : Label} (h : (futureBand K N i).Nonempty) :
    removeEdge i + 1 ∈ futureBand K N i := by
  obtain ⟨m, hm⟩ := h
  rw [futureBand, mem_Ico] at hm ⊢
  omega

/-! ## Number of switches and scalar equations -/

theorem is_switch_iff (m : ℕ) : supportAt m ≠ supportAt (m + 1) ↔ m % 2 = 0 := by
  have h : m = 4 * (m / 4) ∨ m = 4 * (m / 4) + 1 ∨
      m = 4 * (m / 4) + 2 ∨ m = 4 * (m / 4) + 3 := by omega
  rcases h with h | h | h | h
  · have he : (m / 4, F) ∈ supportAt m := by
      simp [supportAt, show (m + 3) / 4 = m / 4 by omega]
    have hn : (m / 4, F) ∉ supportAt (m + 1) := by
      simp [supportAt]
      omega
    exact iff_of_true (fun heq => hn (heq ▸ he)) (by omega)
  · have he : supportAt m = supportAt (m + 1) := by
      conv_lhs => rw [h, support_after_F]
      conv_rhs => rw [h, show 4 * (m / 4) + 1 + 1 = 4 * (m / 4) + 2 by omega, support_middle]
    simp [he, show m % 2 ≠ 0 by omega]
  · have he : (m / 4, G) ∈ supportAt m := by
      simp [supportAt, show (m + 1) / 4 = m / 4 by omega]
    have hn : (m / 4, G) ∉ supportAt (m + 1) := by
      simp [supportAt]
      omega
    exact iff_of_true (fun heq => hn (heq ▸ he)) (by omega)
  · have he : supportAt m = supportAt (m + 1) := by
      conv_lhs => rw [h, support_after_G]
      conv_rhs => rw [show m + 1 = 4 * (m / 4 + 1) by omega, support_start]
    simp [he, show m % 2 ≠ 0 by omega]

/-- Switch edges are counted by comparing actual incident supports. -/
def switchEdges (N : ℕ) : Finset ℕ :=
  (range (4 * N)).filter fun m => supportAt m ≠ supportAt (m + 1)

theorem switches_image (N : ℕ) :
    switchEdges N = (range (2 * N)).image (fun n => 2 * n) := by
  ext m
  simp only [switchEdges, mem_filter, mem_range, is_switch_iff, mem_image]
  constructor
  · intro h
    exact ⟨m / 2, by omega, by omega⟩
  · rintro ⟨n, hn, he⟩
    omega

theorem switch_count (N : ℕ) : (switchEdges N).card = 2 * N := by
  rw [switches_image, card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range]

theorem matching_counts (N : ℕ) (hN : 0 < N) :
    let M := (range (4 * N)).card
    let S := (switchEdges N).card
    M = 4 * N ∧ S = 2 * N ∧ 2 * M + 2 * S = 12 * N ∧
      2 * (M - 1) + 2 + 2 * S = 12 * N := by
  simp [switch_count]
  omega


/-! ## Independence of periodic factors -/

/-- Independent multiplier slot in the prescribed period. -/
def factorSlot (p : ℕ) (i : Label) : Label := (i.1 % p, i.2)

theorem slot_injective_near {p : ℕ} {i a : Label}
    (h1 : i.1 < a.1 + p) (h2 : a.1 < i.1 + p) (he : factorSlot p i = factorSlot p a) :
    i = a := by
  have h : i.1 ≡ a.1 [MOD p] := congrArg Prod.fst he
  have hd := congrArg Prod.snd he
  exact Prod.ext (le_antisymm (h.le_of_lt_add h1) (h.symm.le_of_lt_add h2)) hd

/-- The spectator in a band has a different parameter from every active label,
including a switched external label and labels on a planar edge. -/
theorem passive_slot_ne {K p m : ℕ} {i a : Label} (hp : 2 * K + 6 < p)
    (hm : m ∈ bands K i) (ha : a ∈ activeAt m) : factorSlot p i ≠ factorSlot p a := by
  obtain ⟨hw, hi⟩ := (mem_bands_iff ..).mp hm
  rw [WithinBand] at hw
  have := mem_active_generation ha
  intro he
  have h := slot_injective_near (by omega) (by omega) he
  exact hi (h.symm ▸ ha)

/-- Varying the spectator parameter leaves all active values unchanged. -/
theorem update_active_eq {α : Type*} {K p m : ℕ} {i : Label}
    (hp : 2 * K + 6 < p) (hm : m ∈ bands K i) (b : Label → α) (x : α) :
    ∀ a ∈ activeAt m, Function.update b (factorSlot p i) x (factorSlot p a) = b (factorSlot p a) :=
  fun _ ha => Function.update_of_ne (passive_slot_ne hp hm ha).symm x b

/-! ## Hyperbolic gaps and the number of waiting tests -/

/-- Candidate labels for one test at a given mark. -/
def testCandidates (K m : ℕ) : Finset Label :=
  Icc (m / 4 - K) (m / 4 + K) ×ˢ ({F, G} : Finset Letter)

theorem mem_candidates (K m : ℕ) (i : Label) :
    i ∈ testCandidates K m ↔ WithinBand K i m := by
  rw [testCandidates, mem_product, mem_Icc, WithinBand]
  have h : i.2 ∈ ({F, G} : Finset Letter) := by cases i.2 <;> simp
  exact ⟨fun h' => by omega, fun h' => ⟨by omega, h⟩⟩

theorem candidates_card_le (K m : ℕ) :
    (testCandidates K m).card ≤ 2 * (2 * K + 1) := by
  simp [testCandidates]
  omega


/-- A half-stay is at the source of edge `r/2` for even `r`, at its target for odd `r`. -/
def halfMark (r : ℕ) : ℕ := (r + 1) / 2

/-- Both endpoints are hyperbolic. Every intervening half-stay belongs to the
same band and is elliptic. Here `H i m` is the classification at a *mark*,
so both halves meeting there automatically have identical classification. -/
structure Gap (edges : Label → Finset ℕ) (H : Label → ℕ → Prop) (i : Label)
    (r s : ℕ) : Prop where
  lt : r < s
  covered : ∀ t, r ≤ t → t ≤ s → t / 2 ∈ edges i
  left : H i (halfMark r)
  right : H i (halfMark s)
  between : ∀ t, r < t → t < s → ¬H i (halfMark t)

/-- Both halves of the intermediate mark are present. -/
def Inside (r s m : ℕ) : Prop := 0 < m ∧ r < 2 * m - 1 ∧ 2 * m < s

/-- The test for this gap is made at the last intermediate mark. -/
structure WaitingTest (edges : Label → Finset ℕ) (H : Label → ℕ → Prop)
    (m : ℕ) (i : Label) (r s : ℕ) : Prop extends Gap edges H i r s where
  inside : Inside r s m
  last : ∀ n, Inside r s n → n ≤ m

section Waiting

variable {edges edges' : Label → Finset ℕ} {H : Label → ℕ → Prop}
  {i : Label} {r s r' s' K N m : ℕ}

theorem Gap.mono (g : Gap edges H i r s) (h : edges i ⊆ edges' i) :
    Gap edges' H i r s :=
  ⟨g.lt, fun t hr hs => h (g.covered t hr hs), g.left, g.right, g.between⟩

/-- Gaps with no intermediate mark have adjacent half-stays. Every other gap
ends at the incoming half of the next hyperbolic mark and begins at an outgoing half. -/
theorem Gap.parity (g : Gap edges H i r s) (h : r + 1 < s) :
    r % 2 = 0 ∧ s % 2 = 1 := by
  constructor
  · by_contra hn
    have he : halfMark (r + 1) = halfMark r := by unfold halfMark; omega
    exact g.between (r + 1) (by omega) h (he.symm ▸ g.left)
  · by_contra hn
    have he : halfMark (s - 1) = halfMark s := by unfold halfMark; omega
    exact g.between (s - 1) (by omega) (by omega) (he.symm ▸ g.right)

theorem Gap.test_of_nonadjacent (g : Gap edges H i r s) (h : r + 1 < s) :
    WaitingTest edges H (s / 2) i r s := by
  have := g.parity h
  refine ⟨g, ?_, ?_⟩
  · unfold Inside
    omega
  · intro n hn
    unfold Inside at hn
    omega

theorem WaitingTest.test_mark (t : WaitingTest edges H m i r s) :
    m = s / 2 ∧ s = 2 * m + 1 := by
  have hi := t.inside
  unfold Inside at hi
  have h : r + 1 < s := by omega
  have hm := t.last _ (t.toGap.test_of_nonadjacent h).inside
  have := t.toGap.parity h
  omega

theorem WaitingTest.mark_elliptic (t : WaitingTest edges H m i r s) : ¬H i m := by
  have hi := t.inside
  unfold Inside at hi
  have he : halfMark (2 * m) = m := by unfold halfMark; omega
  rw [← he]
  exact t.between (2 * m) (by omega) (by omega)

theorem WaitingTest.both_halves (t : WaitingTest edges H m i r s) :
    0 < m ∧ m - 1 ∈ edges i ∧ m ∈ edges i := by
  have hi := t.inside
  unfold Inside at hi
  have hl := t.covered (2 * m - 1) (by omega) (by omega)
  have hr := t.covered (2 * m) (by omega) (by omega)
  rw [show (2 * m - 1) / 2 = m - 1 by omega] at hl
  rw [show 2 * m / 2 = m by omega] at hr
  exact ⟨hi.1, hl, hr⟩

/-- For a given label a mark cannot be the last intermediate mark in two gaps. -/
theorem WaitingTest.unique (t : WaitingTest edges H m i r s)
    (u : WaitingTest edges' H m i r' s') : r = r' ∧ s = s' := by
  have ht := t.inside
  have hu := u.inside
  have h₁ := t.test_mark
  have h₂ := u.test_mark
  unfold Inside at ht hu
  refine ⟨le_antisymm ?_ ?_, by omega⟩
  · by_contra h
    exact u.between r (by omega) (by omega) t.left
  · by_contra h
    exact t.between r' (by omega) (by omega) u.left

theorem WaitingTest.mono (t : WaitingTest edges H m i r s) (h : edges i ⊆ edges' i) :
    WaitingTest edges' H m i r s :=
  ⟨t.toGap.mono h, t.inside, t.last⟩

/-- A gap in the truncated chronology is exactly an old gap whose rightmost
half-stay survives and whose label is retained. -/
theorem gap_trim_iff :
    Gap (trimBands K N) H i r s ↔ i.1 ≤ N ∧ s < 8 * N ∧ Gap (bands K) H i r s := by
  constructor
  · intro g
    obtain ⟨hi, hs, _⟩ := (mem_trim_iff ..).mp (g.covered s g.lt.le le_rfl)
    exact ⟨hi, by omega, g.mono (fun _ ha => ((mem_trim_iff ..).mp ha).2.2)⟩
  · rintro ⟨hi, hs, g⟩
    exact ⟨g.lt, fun t h₁ h₂ => (mem_trim_iff ..).mpr ⟨hi, by omega, g.covered t h₁ h₂⟩,
      g.left, g.right, g.between⟩

theorem test_trim_iff :
    WaitingTest (trimBands K N) H m i r s ↔
      i.1 ≤ N ∧ s < 8 * N ∧ WaitingTest (bands K) H m i r s := by
  constructor
  · intro t
    obtain ⟨hi, hs, g⟩ := gap_trim_iff.mp t.toGap
    exact ⟨hi, hs, ⟨g, t.inside, t.last⟩⟩
  · rintro ⟨hi, hs, t⟩
    exact ⟨gap_trim_iff.mpr ⟨hi, hs, t.toGap⟩, t.inside, t.last⟩

end Waiting


/-- A label and the chronological endpoints of its hyperbolic gap. -/
abbrev TestId := Label × ℕ × ℕ

open scoped Classical in
/-- All tests to be made at mark `m` on the infinite itinerary. The incoming
half-stay is bounded by the current mark, so this is a finite set even though
the itinerary is infinite. -/
noncomputable def waitingTests (K : ℕ) (H : Label → ℕ → Prop) (m : ℕ) : Finset TestId :=
  (testCandidates K m ×ˢ (range (2 * m) ×ˢ {2 * m + 1})).filter
    (fun t => WaitingTest (bands K) H m t.1 t.2.1 t.2.2)

theorem mem_waitingTests {K m : ℕ} {H : Label → ℕ → Prop} {t : TestId} :
    t ∈ waitingTests K H m ↔ WaitingTest (bands K) H m t.1 t.2.1 t.2.2 := by
  classical
  rw [waitingTests, mem_filter, mem_product, mem_product, mem_range, mem_singleton,
    mem_candidates]
  refine and_iff_right_of_imp ?_
  intro h
  have hm := h.both_halves.2.2
  have hi := h.inside
  unfold Inside at hi
  exact ⟨((mem_bands_iff ..).mp hm).1, by omega, h.test_mark.2⟩

theorem waitingTests_card_le (K : ℕ) (H : Label → ℕ → Prop) (m : ℕ) :
    (waitingTests K H m).card ≤ 2 * (2 * K + 1) := by
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (candidates_card_le K m)
  · intro t ht
    have hm := (mem_waitingTests.mp ht).both_halves.2.2
    exact (mem_candidates ..).mpr ((mem_bands_iff ..).mp hm).1
  · rintro ⟨i, r, s⟩ ht ⟨i', r', s'⟩ hu he
    change i = i' at he
    subst i'
    have tp := mem_waitingTests.mp ht
    have up := mem_waitingTests.mp hu
    obtain ⟨hr, hs⟩ := tp.unique up
    exact Prod.ext rfl (Prod.ext hr hs)

/-- A prefix cut keeps precisely the tests with their right endpoint in the
prefix. This description works in chronological order for both directions. -/
noncomputable def finiteTests (K N : ℕ) (H : Label → ℕ → Prop) (m : ℕ) : Finset TestId :=
  (waitingTests K H m).filter (fun t => t.1.1 ≤ N ∧ t.2.2 < 8 * N)

theorem mem_finiteTests {K N m : ℕ} {H : Label → ℕ → Prop} {t : TestId} :
    t ∈ finiteTests K N H m ↔ WaitingTest (trimBands K N) H m t.1 t.2.1 t.2.2 := by
  rw [finiteTests, mem_filter, mem_waitingTests, test_trim_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

theorem finiteTests_subset (K N : ℕ) (H : Label → ℕ → Prop) (m : ℕ) :
    finiteTests K N H m ⊆ waitingTests K H m := filter_subset ..

theorem finiteTests_card_le (K N : ℕ) (H : Label → ℕ → Prop) (m : ℕ) :
    (finiteTests K N H m).card ≤ 2 * (2 * K + 1) :=
  (card_le_card (finiteTests_subset ..)).trans (waitingTests_card_le ..)

/-- Any family of choices satisfying the infinite tests also satisfies every
truncation, without choosing new waits. -/
theorem pass_all_truncations {K : ℕ} {H : Label → ℕ → Prop} {P : ℕ → TestId → Prop}
    (h : ∀ m, ∀ t ∈ waitingTests K H m, P m t) :
    ∀ N m, ∀ t ∈ finiteTests K N H m, P m t :=
  fun _ m t ht => h m t ((finiteTests_subset ..) ht)


/-! ## Chronology, orientation and the empty product -/

inductive BandSide where
  | past
  | future
  deriving DecidableEq, Repr

/-- Chronological edges before changing the direction of transport. -/
def chronologicalBand (K N : ℕ) (i : Label) : BandSide → List ℕ
  | .past => List.range' (4 * (i.1 - K)) (pastBand K i).card
  | .future => List.range' (removeEdge i + 1) (futureBand K N i).card

/-- Read from the outer end towards the switch. -/
def travelBand (K N : ℕ) (i : Label) (d : BandSide) : List ℕ :=
  match d with
  | .past => chronologicalBand K N i .past
  | .future => (chronologicalBand K N i .future).reverse

theorem travel_mem_past (K N : ℕ) (i : Label) (m : ℕ) :
    m ∈ travelBand K N i .past ↔ m ∈ pastBand K i := by
  rw [travelBand, chronologicalBand, past_card, List.mem_range'_1, pastBand, mem_Ico]
  omega

theorem travel_mem_future (K N : ℕ) (i : Label) (m : ℕ) :
    m ∈ travelBand K N i .future ↔ m ∈ futureBand K N i := by
  rw [travelBand, List.mem_reverse, chronologicalBand, future_card, List.mem_range'_1,
    futureBand, mem_Ico]
  omega

theorem travel_nodup (K N : ℕ) (i : Label) (d : BandSide) :
    (travelBand K N i d).Nodup := by
  cases d <;> simp [travelBand, chronologicalBand, List.nodup_range']

theorem travel_length_le (K N : ℕ) (i : Label) (d : BandSide) :
    (travelBand K N i d).length ≤ 4 * K + 3 := by
  cases d with
  | past =>
    simp only [travelBand, chronologicalBand, List.length_range']
    exact (past_card_le ..).trans (Nat.le_add_right ..)
  | future =>
    simp only [travelBand, List.length_reverse, chronologicalBand, List.length_range']
    exact future_card_le ..

theorem chronological_prefix (K : ℕ) {N M : ℕ} (h : N ≤ M) (i : Label) (d : BandSide) :
    ∃ tail, chronologicalBand K M i d = chronologicalBand K N i d ++ tail := by
  cases d with
  | past => exact ⟨[], (List.append_nil _).symm⟩
  | future =>
    let n := (futureBand K N i).card
    let m := (futureBand K M i).card
    have hnm : n ≤ m := by
      dsimp [n, m]
      rw [future_card, future_card]
      omega
    refine ⟨List.range' (removeEdge i + 1 + n) (m - n), ?_⟩
    change List.range' _ m = List.range' _ n ++ _
    rw [List.range'_append_1, Nat.add_sub_of_le hnm]

/-- On the future side a shorter chronology removes a prefix of the
outer-to-inner traversal, keeping the same endpoint at the switch. -/
theorem future_suffix (K : ℕ) {N M : ℕ} (h : N ≤ M) (i : Label) :
    ∃ pre, travelBand K M i .future = pre ++ travelBand K N i .future := by
  obtain ⟨tail, ht⟩ := chronological_prefix K h i .future
  exact ⟨tail.reverse, by rw [travelBand, travelBand, ht, List.reverse_append]⟩

theorem travel_past_inner (K N : ℕ) {i : Label} (h : (pastBand K i).Nonempty) :
    ∃ pre, travelBand K N i .past = pre ++ [introEdge i - 1] := by
  have hn := card_pos.mpr h
  rw [travelBand, chronologicalBand]
  generalize hc : (pastBand K i).card = n at hn ⊢
  rw [past_card] at hc
  cases n with
  | zero => omega
  | succ n =>
    rw [List.range'_1_concat]
    obtain ⟨m, hm⟩ := h
    rw [pastBand, mem_Ico] at hm
    refine ⟨List.range' (4 * (i.1 - K)) n, ?_⟩
    rw [show 4 * (i.1 - K) + n = introEdge i - 1 by omega]

theorem travel_future_inner (K N : ℕ) {i : Label} (h : (futureBand K N i).Nonempty) :
    ∃ pre, travelBand K N i .future = pre ++ [removeEdge i + 1] := by
  have hn := card_pos.mpr h
  rw [travelBand, chronologicalBand]
  generalize (futureBand K N i).card = n at hn ⊢
  cases n with
  | zero => omega
  | succ n =>
    rw [List.range', List.reverse_cons]
    exact ⟨_, rfl⟩

/-- Products act on column vectors. The earliest matrix acts first. -/
def orderedProduct {A : Type*} [Monoid A] (T : ℕ → A) (edges : List ℕ) : A :=
  (edges.map T).reverse.prod

theorem ordered_append {A : Type*} [Monoid A] (T : ℕ → A) (u v : List ℕ) :
    orderedProduct T (u ++ v) = orderedProduct T v * orderedProduct T u := by
  simp [orderedProduct]

/-- Reversal inverts each transfer. No commutativity is required. -/
theorem ordered_inverse {A : Type*} [Group A] (T : ℕ → A) (edges : List ℕ) :
    orderedProduct (fun m => (T m)⁻¹) edges.reverse = (orderedProduct T edges)⁻¹ := by
  simp [orderedProduct, List.prod_inv_reverse, Function.comp_def]

/-- Back-propagation cancels the tail of the *same* product exactly. -/
theorem cancel_suffix {A : Type*} [Group A] (T : ℕ → A) (u v : List ℕ) :
    orderedProduct (fun m => (T m)⁻¹) v.reverse * orderedProduct T (u ++ v) =
      orderedProduct T u := by
  rw [ordered_inverse, ordered_append, inv_mul_cancel_left]

/-- Divisors are not inverted on the future side. -/
def bandProducts {A B : Type*} [Monoid A] [Inv A] [Monoid B]
    (T : ℕ → A) (g : ℕ → B) (K N : ℕ) (i : Label) (d : BandSide) : A × B :=
  let route := travelBand K N i d
  let transfer := match d with
    | .past => T
    | .future => fun m => (T m)⁻¹
  (orderedProduct transfer route, orderedProduct g route)

theorem empty_products {A B : Type*} [Monoid A] [Inv A] [Monoid B]
    (T : ℕ → A) (g : ℕ → B) {K N : ℕ} {i : Label} {d : BandSide}
    (h : travelBand K N i d = []) : bandProducts T g K N i d = (1, 1) := by
  simp [bandProducts, h, orderedProduct]

theorem past_F_one_products {A B : Type*} [Monoid A] [Inv A] [Monoid B]
    (T : ℕ → A) (g : ℕ → B) (K N : ℕ) : bandProducts T g K N (1, F) .past = (1, 1) :=
  empty_products _ _ (by simp [travelBand, chronologicalBand, past_F_one])

theorem future_G_last_products {A B : Type*} [Monoid A] [Inv A] [Monoid B]
    (T : ℕ → A) (g : ℕ → B) (K N : ℕ) (hN : 0 < N) :
    bandProducts T g K N (N - 1, G) .future = ((T (4 * N - 1))⁻¹, g (4 * N - 1)) := by
  have ht : travelBand K N (N - 1, G) .future = [4 * N - 1] := by
    rw [travelBand, chronologicalBand, future_G_last K N hN, card_singleton]
    rw [show removeEdge (N - 1, G) + 1 = 4 * N - 1 by simp [removeEdge]; omega]
    rfl
  simp [bandProducts, ht, orderedProduct]

/-! ## Finite label sets and the terminal cut -/

/-- All labels in the finite problem, including the final active pair. -/
def allLabels (N : ℕ) : Finset Label := range (N + 1) ×ˢ univ

/-- The two terminal sums use only these labels. -/
def terminalLabels (N : ℕ) : Finset Label := range N ×ˢ univ

/-- Passive throughout edge `m`, even if active elsewhere. -/
def passiveLabels (N m : ℕ) : Finset Label := allLabels N \ activeAt m

@[simp] theorem mem_allLabels {N : ℕ} {i : Label} :
    i ∈ allLabels N ↔ i.1 ≤ N := by simp [allLabels, Nat.lt_succ_iff]

@[simp] theorem mem_terminalLabels {N : ℕ} {i : Label} :
    i ∈ terminalLabels N ↔ i.1 < N := by simp [terminalLabels]

@[simp] theorem mem_passiveLabels {N m : ℕ} {i : Label} :
    i ∈ passiveLabels N m ↔ i.1 ≤ N ∧ i ∉ activeAt m := by simp [passiveLabels]

theorem terminal_eq (N : ℕ) : terminalLabels N = allLabels N \ supportAt (4 * N) := by
  ext ⟨l, d⟩
  cases d <;> simp [support_start] <;> omega

theorem allLabels_card (N : ℕ) : (allLabels N).card = 2 * (N + 1) := by
  simp [allLabels, Nat.mul_comm]

theorem terminalLabels_card (N : ℕ) : (terminalLabels N).card = 2 * N := by
  simp [terminalLabels, Nat.mul_comm]

theorem active_passive_partition {N m : ℕ} (hm : m < 4 * N) :
    Disjoint (activeAt m) (passiveLabels N m) ∧
      activeAt m ∪ passiveLabels N m = allLabels N := by
  refine ⟨disjoint_left.mpr fun _ ha hp => (mem_passiveLabels.mp hp).2 ha, ?_⟩
  ext i
  rw [mem_union, mem_passiveLabels, mem_allLabels]
  by_cases hi : i ∈ activeAt m
  · exact iff_of_true (Or.inl hi) (active_retained hi hm)
  · simp [hi]

theorem slow_passive {i : Label} {N m n : ℕ} (h : i.1 < m / 4) (hmn : m ≤ n)
    (hn : n < 4 * N) : i ∈ passiveLabels N n ∧ i ∈ terminalLabels N := by
  rw [mem_passiveLabels, mem_terminalLabels]
  refine ⟨⟨by omega, fun hi => ?_⟩, by omega⟩
  have := mem_active_generation hi
  omega

theorem high_passive {i : Label} {N m : ℕ} (hi : i.1 ≤ N) (h : m / 4 + 1 < i.1) :
    i ∈ passiveLabels N m := by
  refine mem_passiveLabels.mpr ⟨hi, fun ha => ?_⟩
  have := mem_active_generation ha
  omega

/-! ## Exact delivery to passive slots

At a marked node the slots outside its support include the external
switch endpoints. They are assigned from those endpoints by a group
action, with the action of the empty product at an endpoint itself.
The statements apply to invertible matrices in particular.
-/

/-- Which switch supplies a slot at mark `m`? -/
def suppliedBy (N m : ℕ) (i : Label) : BandSide → Prop
  | .past => 0 < i.1 ∧ m ≤ introEdge i
  | .future => i.1 < N ∧ removeEdge i < m

theorem unique_supplier {N m : ℕ} {i : Label} (hi : i.1 ≤ N) (hm : m ≤ 4 * N)
    (hs : i ∉ supportAt m) : ∃! d, suppliedBy N m i d := by
  rw [mem_support_iff] at hs
  have h₁ := intro_le_remove i
  have h₂ : 4 * i.1 ≤ removeEdge i := Nat.le_add_right _ _
  by_cases h : m ≤ introEdge i
  · refine ⟨.past, ⟨by omega, h⟩, ?_⟩
    intro d hd
    cases d <;> simp [suppliedBy] at hd ⊢
    omega
  · refine ⟨.future, ⟨by omega, by omega⟩, ?_⟩
    intro d hd
    cases d <;> simp [suppliedBy] at hd ⊢
    omega

theorem passive_supplier {N m : ℕ} {i : Label} (hm : m < 4 * N)
    (hp : i ∈ passiveLabels N m) :
    ∃! d, suppliedBy N m i d ∧ suppliedBy N (m + 1) i d := by
  obtain ⟨hi, hs⟩ := mem_passiveLabels.mp hp
  have hn : i ∉ supportAt m := fun h => hs (mem_union_left _ h)
  obtain ⟨d, hd, hu⟩ := unique_supplier hi hm.le hn
  refine ⟨d, ⟨hd, ?_⟩, fun _ h => hu _ h.1⟩
  rw [mem_active_iff] at hs
  have := intro_le_remove i
  cases d <;> simp only [suppliedBy] at hd ⊢ <;> omega

section Delivery

variable {A V : Type*} [Group A] [MulAction A V]

/-- Forward transfer on the half-open chronological edge interval. -/
def intervalTransfer (T : ℕ → A) (u v : ℕ) : A :=
  orderedProduct T (List.range' u (v - u))

@[simp] theorem transfer_same (T : ℕ → A) (u : ℕ) : intervalTransfer T u u = 1 := by
  simp [intervalTransfer, orderedProduct]

theorem transfer_succ_right (T : ℕ → A) {u v : ℕ} (h : u ≤ v) :
    intervalTransfer T u (v + 1) = T v * intervalTransfer T u v := by
  unfold intervalTransfer
  rw [show v + 1 - u = v - u + 1 by omega, List.range'_1_concat, Nat.add_sub_of_le h,
    ordered_append]
  simp [orderedProduct]

theorem transfer_succ_left (T : ℕ → A) {u v : ℕ} (h : u < v) :
    intervalTransfer T u v = intervalTransfer T (u + 1) v * T u := by
  unfold intervalTransfer
  rw [show v - u = v - (u + 1) + 1 by omega, List.range'_succ]
  simp [orderedProduct]

theorem transfer_solution (T : ℕ → A) (w : ℕ → V) {u v : ℕ} (h : u ≤ v)
    (he : ∀ m, u ≤ m → m < v → w (m + 1) = T m • w m) :
    w v = intervalTransfer T u v • w u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    rw [he v hv (Nat.lt_succ_self v), transfer_succ_right T hv, mul_smul,
      ih (fun m hm hm' => he m hm (Nat.lt_succ_of_lt hm'))]

variable (T : Label → ℕ → A) (z : Label → BandSide → V) (a : Label → ℕ → V)

/-- At a switch, `z` is the corrected external endpoint. In the support,
`a` supplies the marked value. The same matrices are used in both directions. -/
def fillSlots (i : Label) (m : ℕ) : V :=
  if 0 < i.1 ∧ m ≤ introEdge i then
    (intervalTransfer (T i) m (introEdge i))⁻¹ • z i .past
  else if removeEdge i < m then
    intervalTransfer (T i) (removeEdge i + 1) m • z i .future
  else a i m

theorem fill_support {i : Label} {m : ℕ} (h : i ∈ supportAt m) :
    fillSlots T z a i m = a i m := by
  rw [mem_support_iff] at h
  simp [fillSlots, show ¬(0 < i.1 ∧ m ≤ introEdge i) by omega, show ¬removeEdge i < m by omega]

theorem fill_past {i : Label} {m : ℕ} (hi : 0 < i.1) (hm : m ≤ introEdge i) :
    fillSlots T z a i m = (intervalTransfer (T i) m (introEdge i))⁻¹ • z i .past := by
  simp [fillSlots, hi, hm]

theorem fill_future {i : Label} {m : ℕ} (hm : removeEdge i < m) :
    fillSlots T z a i m = intervalTransfer (T i) (removeEdge i + 1) m • z i .future := by
  have := intro_le_remove i
  simp [fillSlots, show ¬m ≤ introEdge i by omega, hm]

theorem fill_intro {i : Label} (hi : 0 < i.1) :
    fillSlots T z a i (introEdge i) = z i .past := by
  rw [fill_past T z a hi le_rfl]
  simp

theorem fill_remove (i : Label) :
    fillSlots T z a i (removeEdge i + 1) = z i .future := by
  rw [fill_future T z a (Nat.lt_succ_self _)]
  simp

theorem fill_passive {i : Label} {m : ℕ} (h : i ∉ activeAt m) :
    fillSlots T z a i (m + 1) = T i m • fillSlots T z a i m := by
  rw [mem_active_iff] at h
  by_cases hm : m < introEdge i
  · have hi : 0 < i.1 := by
      have h' : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
      omega
    rw [fill_past T z a hi hm, fill_past T z a hi hm.le, transfer_succ_left (T i) hm,
      mul_inv_rev, mul_smul, smul_inv_smul]
  · have h' : removeEdge i < m := by omega
    rw [fill_future T z a (Nat.lt_succ_of_lt h'), fill_future T z a h',
      transfer_succ_right (T i) h', mul_smul]

/-- The extension is uniquely forced on the finite set of retained slots. -/
theorem fill_unique {N : ℕ} (w : Label → ℕ → V)
    (hs : ∀ i m, i.1 ≤ N → m ≤ 4 * N → i ∈ supportAt m → w i m = a i m)
    (hp : ∀ i, 0 < i.1 → i.1 ≤ N → w i (introEdge i) = z i .past)
    (hf : ∀ i, i.1 < N → w i (removeEdge i + 1) = z i .future)
    (he : ∀ i m, i.1 ≤ N → m < 4 * N → i ∉ activeAt m → w i (m + 1) = T i m • w i m)
    {i : Label} {m : ℕ} (hi : i.1 ≤ N) (hm : m ≤ 4 * N) :
    w i m = fillSlots T z a i m := by
  by_cases h : i ∈ supportAt m
  · rw [hs i m hi hm h, fill_support T z a h]
  obtain ⟨d, hd, _⟩ := unique_supplier hi hm h
  cases d with
  | past =>
    obtain ⟨hl, hu⟩ := hd
    have hc : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
    have hw := transfer_solution (T i) (w i) hu (fun n _ hn =>
      he i n hi (by omega) (by rw [mem_active_iff]; omega))
    rw [fill_past T z a hl hu, ← hp i hl hi, hw, inv_smul_smul]
  | future =>
    obtain ⟨hl, hu⟩ := hd
    have hw := transfer_solution (T i) (w i) hu (fun n hn hn' =>
      he i n hi (by omega) (by rw [mem_active_iff]; omega))
    rw [fill_future T z a hu, hw, hf i hl]

theorem transfer_split (U : ℕ → A) {u v w : ℕ} (hu : u ≤ v) (hw : v ≤ w) :
    intervalTransfer U u w = intervalTransfer U v w * intervalTransfer U u v := by
  unfold intervalTransfer
  rw [← ordered_append]
  have h := List.range'_append_1 (s := u) (m := v - u) (n := w - v)
  rw [Nat.add_sub_of_le hu, show v - u + (w - v) = w - u by omega] at h
  rw [h]

variable {B : Type*} [Monoid B] (g : ℕ → B)

theorem past_product (K N : ℕ) (i : Label) :
    (bandProducts (T i) g K N i .past).1 =
      intervalTransfer (T i) (4 * (i.1 - K)) (introEdge i) := by
  simp [bandProducts, travelBand, chronologicalBand, past_card, intervalTransfer]

theorem future_product (K N : ℕ) (i : Label) :
    (bandProducts (T i) g K N i .future).1 =
      (intervalTransfer (T i) (removeEdge i + 1) (4 * min N (i.1 + K + 1)))⁻¹ := by
  simp [bandProducts, travelBand, ordered_inverse, chronologicalBand, future_card,
    intervalTransfer]

/-- If the endpoint vector is the image of an outer vector under the actual past
product, then propagation back to *every* intermediate mark uses just a prefix
of that product on the same outer vector. -/
theorem fill_past_prefix {K N m : ℕ} {i : Label} {z₀ : V} (hi : 0 < i.1)
    (hu : 4 * (i.1 - K) ≤ m) (hv : m ≤ introEdge i)
    (hz : z i .past = (bandProducts (T i) g K N i .past).1 • z₀) :
    fillSlots T z a i m = intervalTransfer (T i) (4 * (i.1 - K)) m • z₀ := by
  rw [fill_past T z a hi hv, hz, past_product, transfer_split (T i) hu hv,
    mul_smul, inv_smul_smul]

/-- The future prefix is read backward from the outer mark. -/
theorem fill_future_prefix {K N m : ℕ} {i : Label} {z₀ : V} (hu : removeEdge i + 1 ≤ m)
    (hv : m ≤ 4 * min N (i.1 + K + 1))
    (hz : z i .future = (bandProducts (T i) g K N i .future).1 • z₀) :
    fillSlots T z a i m =
      (intervalTransfer (T i) m (4 * min N (i.1 + K + 1)))⁻¹ • z₀ := by
  rw [fill_future T z a hu, hz, future_product, transfer_split (T i) hu hv,
    mul_inv_rev, mul_smul, smul_inv_smul]

end Delivery

/-! ## Scalar counts from the actual section slots -/

theorem active_F_switch (j : ℕ) :
    activeAt (4 * j) = insert (j + 1, F) (supportAt (4 * j)) := by
  rw [activeAt, support_start, support_after_F]
  ext i
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

theorem active_G_switch (j : ℕ) :
    activeAt (4 * j + 2) = insert (j + 1, G) (supportAt (4 * j + 2)) := by
  rw [activeAt, support_middle, show 4 * j + 2 + 1 = 4 * j + 3 by omega, support_after_G]
  ext i
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

theorem active_card (m : ℕ) :
    (activeAt m).card = if supportAt m ≠ supportAt (m + 1) then 3 else 2 := by
  by_cases h : supportAt m ≠ supportAt (m + 1)
  · rw [ite_eq_left h]
    rw [is_switch_iff] at h
    obtain ⟨j, hj⟩ : ∃ j, m = 4 * j ∨ m = 4 * j + 2 := ⟨m / 4, by omega⟩
    rcases hj with rfl | rfl
    · rw [active_F_switch, card_insert_of_notMem, support_card]
      simp [support_start]
    · rw [active_G_switch, card_insert_of_notMem, support_card]
      simp [support_middle]
  · simp [activeAt, not_not.mp h, support_card]

/-- Omit the marked F pair at the source or the target. On an F switch
the erased labels differ. On a G switch the internal G slots differ. -/
def chartSlots (m : ℕ) (target : Bool) : Finset Label :=
  let k := if target then m + 1 else m
  (activeAt m).erase ((k + 3) / 4, F)

theorem chart_card (m : ℕ) (target : Bool) :
    (chartSlots m target).card = (activeAt m).card - 1 := by
  unfold chartSlots
  apply card_erase_of_mem
  cases target <;> simp [activeAt, supportAt]

/-- Index set for the two real components of every retained section pair. -/
def chartScalars (N : ℕ) (target : Bool) : Finset (Σ _ : ℕ, Label × Fin 2) :=
  (range (4 * N)).sigma fun m => chartSlots m target ×ˢ univ

theorem active_dimension_sum (N : ℕ) :
    (∑ m ∈ range (4 * N), 2 * ((activeAt m).card - 1)) = 12 * N := by
  calc
    _ = ∑ m ∈ range (4 * N), (2 + if supportAt m ≠ supportAt (m + 1) then 2 else 0) := by
      apply sum_congr rfl
      intro m _
      rw [active_card]
      split <;> rfl
    _ = 12 * N := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range]
      change (4 * N) • (2 : ℕ) + (switchEdges N).card • (2 : ℕ) = _
      rw [switch_count, smul_eq_mul, smul_eq_mul]
      omega

theorem chartScalars_card (N : ℕ) (target : Bool) :
    (chartScalars N target).card = 12 * N := by
  rw [chartScalars, card_sigma, ← active_dimension_sum N]
  apply sum_congr rfl
  intro m _
  rw [card_product, chart_card, card_fin, Nat.mul_comm]

/-- Two scalar joins per interior mark, one equation at each global end,
and an external projection at each endpoint of every switch. -/
theorem chart_balance (N : ℕ) (hN : 0 < N) (target : Bool) :
    (chartScalars N target).card =
      (Ico 1 (4 * N) ×ˢ (univ : Finset (Fin 2))).card +
      (univ : Finset (Fin 2)).card +
      (switchEdges N ×ˢ (univ : Finset (Fin 2))).card := by
  simp only [chartScalars_card, card_product, Nat.card_Ico, card_fin, switch_count]
  omega

end Kirchhoff.Cascade
