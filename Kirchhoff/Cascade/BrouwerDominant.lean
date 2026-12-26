module

public import Kirchhoff.Cascade.BrouwerOrders
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# A finite dominance principle

A finite set of points has one label each and a score for each possible
label. There is a nonempty subset such that any point has some label used
in the subset at which its score is no larger than every score in the
subset. Ties are broken by an auxiliary numbering only for the incidence
count.
-/

noncomputable section
open Finset Sum

namespace Kirchhoff.Cascade.Brouwer

variable {I V : Type*} [Fintype I] [Fintype V]

namespace OrderData

variable (d : OrderData I V) [DecidableEq I] [DecidableEq V]

/-- The boundary ridge omits one label, which forces its unique extension
to be the best original point in the corresponding order. -/
theorem boundary (k : I) [Nonempty V] :
    let r := (univ.erase k).image (inl : I → I ⊕ V)
    d.Dominant r ∧ ∃! z, z ∉ r ∧ d.Dominant (insert z r) := by
  intro r
  have h : ∀ t : V, ∀ z ∈ r, d.rank k (inr t) ≤ d.rank k z := by
    intro t z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact (d.other k j (mem_erase.mp hj).1 t).le
  have h₁ : ∀ z ∉ r, d.Dominant (insert z r) → ∀ t : V, d.rank k (inr t) ≤ d.rank k z := by
    intro z _ hd t
    obtain ⟨i, hi⟩ := hd t
    by_cases hik : i = k
    · subst i
      exact hi _ (mem_insert_self _ _)
    have hm : inl i ∈ r := mem_image_of_mem _ (mem_erase.mpr ⟨hik, mem_univ _⟩)
    have hi' := hi _ (mem_insert_of_mem hm)
    rw [d.own] at hi'
    exact ((d.pos i t).not_ge hi').elim
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V)
    (fun t => d.rank k (inr t)) univ_nonempty
  refine ⟨fun t => ⟨k, h t⟩, inr v, ⟨?_, ?_⟩, ?_⟩
  · simp [r]
  · intro t
    refine ⟨k, ?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | h'
    · exact hv t (mem_univ _)
    · exact h t u h'
  · rintro z ⟨hz, hd⟩
    have he := h₁ z hz hd v
    cases z with
    | inr w => exact d.inj k (le_antisymm (hv w (mem_univ _)) he)
    | inl i =>
      by_cases hik : i = k
      · subst i
        rw [d.own] at he
        exact ((d.pos k v).not_ge he).elim
      exact (hz (mem_image_of_mem _ (mem_erase.mpr ⟨hik, mem_univ _⟩))).elim

/-- A dominant, fully labelled set, with boundary points still included. -/
theorem full [Nonempty I] [Nonempty V] (c : V → I) :
    ∃ s : Finset (I ⊕ V), d.Dominant s ∧ s.image (Sum.elim id c) = univ := by
  let k := Classical.arbitrary I
  let r₀ := (univ.erase k).image (inl : I → I ⊕ V)
  let f := Sum.elim (id : I → I) c
  obtain ⟨hr₀, hone⟩ := d.boundary k
  have hc₀ : #r₀ + 1 = Fintype.card I := by
    unfold r₀
    rw [card_image_of_injective _ Sum.inl_injective, card_erase_of_mem (mem_univ _),
      card_univ]
    have := Fintype.card_pos (α := I)
    omega
  have hi₀ : r₀.image f = univ.erase k := by
    unfold r₀
    rw [image_image]
    exact image_id
  have htwo : ∀ r : Finset (I ⊕ V), d.Dominant r → #r + 1 = Fintype.card I →
      r.image f = univ.erase k → r ≠ r₀ →
      ∃ x y, x ≠ y ∧ ∀ z, (z ∉ r ∧ d.Dominant (insert z r)) ↔ z = x ∨ z = y := by
    intro r hr hrc hri hne
    by_cases h : ∃ t : V, inr t ∈ r
    · obtain ⟨_, ht⟩ := h
      exact d.two_extensions ht hr hrc
    apply (hne _).elim
    apply eq_of_subset_of_card_le _ (by omega)
    rintro (i | t) hz
    · have hi : f (inl i) ∈ r.image f := mem_image_of_mem _ hz
      rw [hri] at hi
      exact mem_image_of_mem _ (show i ∈ univ.erase k from hi)
    · exact (h ⟨t, hz⟩).elim
  obtain ⟨s, hs, _, hi⟩ := parity d.Dominant (fun h => d.down h) f k r₀ hr₀ hc₀ hi₀ hone htwo
  exact ⟨s, hs, hi⟩

end OrderData

section Scores

variable {β : Type*} [LinearOrder β]

private def key (v : V → β) (x : V) : β ×ₗ Fin (Fintype.card V) :=
  toLex (v x, Fintype.equivFin V x)

private def position (v : V → β) (x : V) : ℕ :=
  #{y : V | key v y < key v x}

private theorem position_lt {v : V → β} {x y : V} (h : key v x < key v y) :
    position v x < position v y := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hz).2 h⟩
  · intro h'
    exact (lt_irrefl _ (mem_filter.mp h').2)

private theorem position_inj (v : V → β) : Function.Injective (position v) := by
  intro x y h
  rcases lt_trichotomy (key v x) (key v y) with hlt | he | hgt
  · exact ((position_lt hlt).ne h).elim
  · exact (Fintype.equivFin V).injective (congrArg (fun z => (ofLex z).2) he)
  · exact ((position_lt hgt).ne h.symm).elim

/-- Realize arbitrary scores by strict finite orders, preserving weak inequalities. -/
private theorem realize (w : V → I → β) :
    ∃ d : OrderData I V, ∀ i x y, d.rank i (inr x) ≤ d.rank i (inr y) → w x i ≤ w y i := by
  classical
  let rank (i : I) := Sum.elim
    (fun j => if j = i then 0 else Fintype.card V + 2 + (Fintype.equivFin I j).val)
    (fun x => position (fun t => w t i) x + 1)
  have hpos (i : I) (x : V) : 0 < rank i (inr x) := Nat.succ_pos _
  have hown (i : I) : rank i (inl i) = 0 := by simp [rank]
  have hother (i j : I) (h : j ≠ i) (x : V) : rank i (inr x) < rank i (inl j) := by
    have hcard : position (fun t => w t i) x ≤ Fintype.card V := card_le_univ _
    simp only [rank, Sum.elim_inl, Sum.elim_inr, ite_eq_right h]
    omega
  have hinj (i : I) : Function.Injective (rank i) := by
    have hne : ∀ j x, rank i (inl j) ≠ rank i (inr x) := by
      intro j x
      by_cases h : j = i
      · subst j
        rw [hown]
        exact (hpos i x).ne
      exact (hother i j h x).ne'
    rintro (j | x) (k | y) e
    · simp only [rank, Sum.elim_inl] at e
      split at e <;> split at e
      · congr 1
        exact Eq.trans ‹j = i› (Eq.symm ‹k = i›)
      · omega
      · omega
      · congr 1
        exact (Fintype.equivFin I).injective (Fin.ext (Nat.add_left_cancel e))
    · exact (hne j y e).elim
    · exact (hne k x e.symm).elim
    · congr 1
      exact position_inj (fun t => w t i) (Nat.add_right_cancel e)
  refine ⟨⟨rank, hinj, hown, hpos, hother⟩, ?_⟩
  intro i x y h
  change position (fun t => w t i) x + 1 ≤ position (fun t => w t i) y + 1 at h
  by_contra hxy
  have hk : key (fun t => w t i) y < key (fun t => w t i) x :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl (lt_of_not_ge hxy))
  exact (position_lt hk).not_ge (Nat.le_of_succ_le_succ h)

/-- Finite dominance lemma, allowing arbitrary scores and ties. -/
theorem dominant [Nonempty I] [Nonempty V] (w : V → I → β) (c : V → I) :
    ∃ s : Finset V, ∀ x : V, ∃ y ∈ s, ∀ z ∈ s, w x (c y) ≤ w z (c y) := by
  classical
  obtain ⟨d, hd⟩ := realize w
  obtain ⟨S, hS, hfull⟩ := d.full c
  refine ⟨univ.filter (fun t => inr t ∈ S), ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hS x
  obtain ⟨v, hv, he⟩ := mem_image.mp (hfull.symm ▸ mem_univ i :
    i ∈ S.image (Sum.elim id c))
  cases v with
  | inl j =>
    change j = i at he
    subst j
    have h := hi _ hv
    rw [d.own] at h
    exact ((d.pos i x).not_ge h).elim
  | inr y =>
    change c y = i at he
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, hv⟩, ?_⟩
    intro z hz
    rw [he]
    exact hd i x z (hi _ (mem_filter.mp hz).2)

end Scores

end Kirchhoff.Cascade.Brouwer
