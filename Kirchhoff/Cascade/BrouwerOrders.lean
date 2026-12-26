module

public import Kirchhoff.Cascade.BrouwerParity
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Dominant subsets of a finite family of strict orders

For each order we adjoin a boundary vertex with that order's label.
It ranks below every original point in its own order, and above all
original points in each other order. A set is dominant if every original
point is at or below the set's minimum in at least one order.

Every dominant ridge containing an original point extends in exactly two
ways. The proof finds the two coincident minima, then maximizes the rank
among points lowering just one of them. This gives the incidence count
needed for a fully labelled dominant set.
-/

noncomputable section

open Finset Sum

namespace Kirchhoff.Cascade.Brouwer

variable {I V : Type*}

/-- Ranks on labelled boundary vertices and original points. -/
structure OrderData (I V : Type*) where
  rank : I → I ⊕ V → ℕ
  inj : ∀ i, Function.Injective (rank i)
  own : ∀ i, rank i (inl i) = 0
  pos : ∀ i x, 0 < rank i (inr x)
  other : ∀ i j, j ≠ i → ∀ x, rank i (inr x) < rank i (inl j)

namespace OrderData

variable (d : OrderData I V)

/-- A set from which every original point is bounded above in some order. -/
def Dominant (s : Finset (I ⊕ V)) : Prop :=
  ∀ t : V, ∃ i : I, ∀ z ∈ s, d.rank i (inr t) ≤ d.rank i z

theorem down {r s : Finset (I ⊕ V)} (hrs : r ⊆ s) (hs : d.Dominant s) :
    d.Dominant r := by
  intro t
  obtain ⟨i, hi⟩ := hs t
  exact ⟨i, fun z hz => hi z (hrs hz)⟩

def Minima (s : Finset (I ⊕ V)) (m : I → I ⊕ V) : Prop :=
  ∀ i, m i ∈ s ∧ ∀ z ∈ s, d.rank i (m i) ≤ d.rank i z

/-- The `i`th minimum strictly decreases and the others strictly beat the
new point in their respective orders. -/
def Gate (m : I → I ⊕ V) (i : I) (z : I ⊕ V) : Prop :=
  d.rank i z < d.rank i (m i) ∧ ∀ j, j ≠ i → d.rank j (m j) < d.rank j z

theorem gate_disjoint {m : I → I ⊕ V} {i j : I} {z : I ⊕ V}
    (hi : d.Gate m i z) (hj : d.Gate m j z) : i = j := by
  by_contra h
  exact (hi.2 j (Ne.symm h)).not_ge hj.1.le

variable [DecidableEq I] [DecidableEq V] [Fintype I]

theorem image_minima {s : Finset (I ⊕ V)} {m : I → I ⊕ V}
    (hs : d.Dominant s) (hm : d.Minima s m) : univ.image m = s := by
  ext z
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (hm i).1
  · intro hz
    cases z with
    | inl j =>
      refine mem_image.mpr ⟨j, mem_univ _, d.inj j (le_antisymm ((hm j).2 _ hz) ?_)⟩
      rw [d.own]
      exact Nat.zero_le _
    | inr t =>
      obtain ⟨i, hi⟩ := hs t
      exact mem_image.mpr ⟨i, mem_univ _,
        d.inj i (le_antisymm ((hm i).2 _ hz) (hi _ (hm i).1))⟩

/-- Each extension of a ridge has exactly one new minimum, replacing
one of the repeated old minima. -/
theorem gate_of_extension {s : Finset (I ⊕ V)} {m : I → I ⊕ V}
    (hm : d.Minima s m) (hc : #s + 1 = Fintype.card I)
    {z : I ⊕ V} (hz : z ∉ s) (hd : d.Dominant (insert z s)) :
    ∃ i, d.Gate m i z ∧ ∃ j, j ≠ i ∧ m j = m i := by
  let n (i : I) := if d.rank i z < d.rank i (m i) then z else m i
  have hn : d.Minima (insert z s) n := by
    intro i
    by_cases h : d.rank i z < d.rank i (m i)
    · simp only [n, ite_eq_left h]
      refine ⟨mem_insert_self _ _, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with h' | h'
      · rw [h']
      · exact h.le.trans ((hm i).2 _ h')
    · simp only [n, ite_eq_right h]
      refine ⟨mem_insert_of_mem (hm i).1, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with h' | h'
      · rw [h']
        exact le_of_not_gt h
      · exact (hm i).2 _ h'
  have him := d.image_minima hd hn
  have hinj : Set.InjOn n ↑(univ : Finset I) :=
    card_image_iff.mp (by rw [him, card_insert_of_notMem hz, hc, card_univ])
  obtain ⟨i, _, hi⟩ := mem_image.mp (him.symm ▸ mem_insert_self z s : z ∈ univ.image n)
  have hzi : d.rank i z < d.rank i (m i) := by
    by_contra h
    exact hz (hi ▸ (show n i ∈ s from by simpa [n, h] using (hm i).1))
  have hrest : ∀ j, j ≠ i → d.rank j (m j) < d.rank j z := by
    intro j hji
    have e : n j ≠ z :=
      fun h => hji (hinj (mem_univ _) (mem_univ _) (h.trans hi.symm))
    have h1 : ¬d.rank j z < d.rank j (m j) := fun h => e (ite_eq_left h)
    exact lt_of_le_of_ne (le_of_not_gt h1)
      (fun h => hz (d.inj j h ▸ (hm j).1))
  refine ⟨i, ⟨hzi, hrest⟩, ?_⟩
  have hmi : m i ∈ univ.image n := by rw [him]; exact mem_insert_of_mem (hm i).1
  obtain ⟨j, _, hj⟩ := mem_image.mp hmi
  have hji : j ≠ i := by
    intro e
    subst j
    exact hz ((hj.symm.trans hi) ▸ (hm i).1)
  exact ⟨j, hji, (ite_eq_right (hrest j hji).not_gt : n j = m j).symm.trans hj⟩

section
omit [Fintype I] [DecidableEq I] [DecidableEq V]

theorem rank_lt_other {s : Finset (I ⊕ V)} {m : I → I ⊕ V} {t : V}
    (ht : inr t ∈ s) (hm : d.Minima s m) {i j : I} (h : i ≠ j) :
    d.rank i (m i) < d.rank i (inl j) :=
  lt_of_le_of_lt ((hm i).2 _ ht) (d.other i j h.symm t)

theorem gate_nonempty {s : Finset (I ⊕ V)} {m : I → I ⊕ V} {t : V}
    (ht : inr t ∈ s) (hm : d.Minima s m) {i j : I}
    (hne : i ≠ j) (he : m i = m j) : d.Gate m i (inl i) := by
  constructor
  · refine lt_of_le_of_ne (by rw [d.own]; exact Nat.zero_le _) ?_
    intro h
    have e := (d.inj i h).trans he
    exact (d.rank_lt_other ht hm hne.symm).ne (congrArg (d.rank j) e.symm)
  · exact fun _ h => d.rank_lt_other ht hm h

end

section
omit [Fintype I]

/-- A maximal point lowering a repeated minimum gives an extension. -/
theorem extend {s : Finset (I ⊕ V)} {m : I → I ⊕ V} (hs : d.Dominant s)
    (hm : d.Minima s m) {i j : I} (hne : i ≠ j) (he : m i = m j)
    {z : I ⊕ V} (hz : d.Gate m i z)
    (hmax : ∀ w, d.Gate m i w → d.rank i w ≤ d.rank i z) :
    z ∉ s ∧ d.Dominant (insert z s) := by
  refine ⟨fun h => hz.1.not_ge ((hm i).2 z h), ?_⟩
  intro t
  by_cases h : ∃ k, k ≠ i ∧ d.rank k (inr t) ≤ d.rank k (m k)
  · obtain ⟨k, hki, hk⟩ := h
    refine ⟨k, ?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | h'
    · exact hk.trans (hz.2 k hki).le
    · exact hk.trans ((hm k).2 _ h')
  have hrest : ∀ k, k ≠ i → d.rank k (m k) < d.rank k (inr t) :=
    fun k hki => lt_of_not_ge (fun e => h ⟨k, hki, e⟩)
  obtain ⟨k, hk⟩ := hs t
  have hki : k = i := by
    by_contra hk'
    exact (hrest k hk').not_ge (hk _ (hm k).1)
  subst k
  have hl : d.rank i (inr t) < d.rank i (m i) := by
    refine lt_of_le_of_ne (hk _ (hm i).1) ?_
    intro e
    exact (hrest j hne.symm).ne (congrArg (d.rank j) ((d.inj i e).trans he).symm)
  refine ⟨i, ?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl | h'
  · exact hmax _ ⟨hl, hrest⟩
  · exact hk _ h'

/-- Conversely, every extension maximizes the rank at its unique gate. -/
theorem maximal {s : Finset (I ⊕ V)} {m : I → I ⊕ V} (hm : d.Minima s m)
    {i : I} {z : I ⊕ V} (hd : d.Dominant (insert z s)) :
    ∀ w, d.Gate m i w → d.rank i w ≤ d.rank i z := by
  intro w hw
  cases w with
  | inl j =>
    by_cases h : j = i
    · subst j
      rw [d.own]
      exact Nat.zero_le _
    have h' := hw.2 j h
    rw [d.own] at h'
    exact (Nat.not_lt_zero _ h').elim
  | inr t =>
    obtain ⟨j, hj⟩ := hd t
    by_cases h : j = i
    · subst j
      exact hj _ (mem_insert_self _ _)
    exact ((hw.2 j h).not_ge (hj _ (mem_insert_of_mem (hm j).1))).elim

end

variable [Fintype V]

theorem unique_gate_extension {s : Finset (I ⊕ V)} {m : I → I ⊕ V} {t : V}
    (ht : inr t ∈ s) (hs : d.Dominant s) (hm : d.Minima s m)
    {i j : I} (hne : i ≠ j) (he : m i = m j) :
    ∃ z, (z ∉ s ∧ d.Dominant (insert z s)) ∧ d.Gate m i z ∧
         ∀ y, d.Dominant (insert y s) → d.Gate m i y → y = z := by
  classical
  let G : Finset (I ⊕ V) := univ.filter (d.Gate m i)
  have hG : G.Nonempty :=
    ⟨inl i, mem_filter.mpr ⟨mem_univ _, d.gate_nonempty ht hm hne he⟩⟩
  obtain ⟨z, hzg, hmax⟩ := exists_max_image G (d.rank i) hG
  have hz := (mem_filter.mp hzg).2
  have h : ∀ w, d.Gate m i w → d.rank i w ≤ d.rank i z :=
    fun w hw => hmax w (mem_filter.mpr ⟨mem_univ _, hw⟩)
  refine ⟨z, d.extend hs hm hne he hz h, hz, ?_⟩
  intro y hdy hy
  exact d.inj i (le_antisymm (h y hy) (d.maximal hm (i := i) hdy z hz))

theorem two_extensions {s : Finset (I ⊕ V)} {t : V} (ht : inr t ∈ s)
    (hs : d.Dominant s) (hc : #s + 1 = Fintype.card I) :
    ∃ x y, x ≠ y ∧ ∀ z, (z ∉ s ∧ d.Dominant (insert z s)) ↔ z = x ∨ z = y := by
  choose m hm using fun i => exists_min_image s (d.rank i) ⟨_, ht⟩
  have him := d.image_minima hs (m := m) hm
  have h : #(univ.image m) + 1 = #(univ : Finset I) := by rw [him, hc, card_univ]
  obtain ⟨i, _, j, _, hij, he, hu⟩ := duplicates h
  obtain ⟨x, hx, hxi, hux⟩ := d.unique_gate_extension ht hs hm hij he
  obtain ⟨y, hy, hyj, huy⟩ := d.unique_gate_extension ht hs hm hij.symm he.symm
  refine ⟨x, y, fun e => hij (d.gate_disjoint (e ▸ hxi) hyj), ?_⟩
  intro z
  constructor
  · rintro ⟨hz, hdz⟩
    obtain ⟨k, hzk, l, hlk, hel⟩ := d.gate_of_extension hm hc hz hdz
    rcases hu k (mem_univ _) ⟨l, mem_univ _, hlk, hel⟩ with hki | hkj
    · exact .inl (hux z hdz (hki ▸ hzk))
    · exact .inr (huy z hdz (hkj ▸ hzk))
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

end OrderData

end Kirchhoff.Cascade.Brouwer
