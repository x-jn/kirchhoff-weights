module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# An incidence count for finite labelled families

The counting argument only uses deletion of one vertex. In particular, it
does not require a geometric realization or a triangulation of a simplex.
-/

open Finset

namespace Kirchhoff.Cascade.Brouwer

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- If two arguments have the same value, either one can be removed
without changing the image. -/
theorem image_erase_eq {s : Finset A} {f : A → B} {a b : A} (hb : b ∈ s)
    (hne : a ≠ b) (he : f a = f b) : (s.erase a).image f = s.image f := by
  apply Subset.antisymm (image_subset_image (erase_subset _ _))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  by_cases h : x = a
  · subst x
    exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hne.symm, hb⟩, he.symm⟩
  · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h, hx⟩, rfl⟩

/-- When the image loses exactly one element, precisely two arguments
have a repeated value. -/
theorem duplicates {s : Finset A} {f : A → B} (h : #(s.image f) + 1 = #s) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b ∧
      ∀ i ∈ s, (∃ j ∈ s, j ≠ i ∧ f j = f i) → i = a ∨ i = b := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := exists_ne_map_eq_of_card_image_lt
    (s := s) (f := f) (by omega)
  have aux : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Set.InjOn f ↑(s.erase x) := by
    intro x hx y hy hxy e
    rw [← card_image_iff, image_erase_eq hy hxy e, card_erase_of_mem hx]
    omega
  refine ⟨a, ha, b, hb, hab, he, ?_⟩
  rintro i hi ⟨j, hj, hji, eji⟩
  by_cases ha' : i = a
  · exact .inl ha'
  by_cases hb' : i = b
  · exact .inr hb'
  have ja : j = a := by
    by_contra hja
    exact hji (aux a ha b hb hab he (mem_erase.mpr ⟨hja, hj⟩)
      (mem_erase.mpr ⟨ha', hi⟩) eji)
  subst j
  exact (hji (aux b hb a ha hab.symm he.symm (mem_erase.mpr ⟨hab, ha⟩)
    (mem_erase.mpr ⟨hb', hi⟩) eji)).elim

theorem eq_insert_of_card {r s : Finset A} (hrs : r ⊆ s) (h : #r + 1 = #s) :
    ∃ x ∉ r, insert x r = s := by
  obtain ⟨x, hx, hxr⟩ := exists_mem_notMem_of_card_lt_card (s := r) (t := s) (by omega)
  exact ⟨x, hxr, eq_of_subset_of_card_le (insert_subset hx hrs)
    (by rw [card_insert_of_notMem hxr, h])⟩

theorem eq_erase_of_card {r s : Finset A} (hrs : r ⊆ s) (h : #r + 1 = #s) :
    ∃ x ∈ s, s.erase x = r := by
  obtain ⟨x, hx, rfl⟩ := eq_insert_of_card hrs h
  exact ⟨x, mem_insert_self _ _, erase_insert hx⟩

private theorem erase_preserves_iff {s : Finset A} {f : A → B} {x : A} (hx : x ∈ s) :
    (s.erase x).image f = s.image f ↔ ∃ y ∈ s, y ≠ x ∧ f y = f x := by
  constructor
  · intro e
    obtain ⟨y, hy, he⟩ := mem_image.mp
      (show f x ∈ (s.erase x).image f from e.symm ▸ mem_image_of_mem _ hx)
    exact ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1, he⟩
  · rintro ⟨y, hy, hne, he⟩
    exact image_erase_eq hy hne.symm he.symm

variable [Fintype A] [Fintype B]

open scoped Classical

/-- All deletions covering every colour but `k`, under the assumption
that the original set misses at least one colour. -/
private theorem deletions_even (D : Finset A → Prop)
    (hdown : ∀ {r s}, r ⊆ s → D s → D r)
    (c : A → B) (k : B) (s : Finset A) (hs : D s)
    (hc : #s = Fintype.card B) (hmiss : s.image c ≠ univ) :
    2 ∣ #{r : Finset A | (D r ∧ #r + 1 = Fintype.card B ∧ r.image c = univ.erase k)
        ∧ r ⊆ s} := by
  let R : Finset (Finset A) := {r : Finset A | (D r ∧ #r + 1 = Fintype.card B ∧ r.image c = univ.erase k)
        ∧ r ⊆ s}
  change 2 ∣ #R
  by_cases hn : R.Nonempty
  · obtain ⟨r, hr⟩ := hn
    obtain ⟨⟨_, hrc, hri⟩, hrs⟩ := (mem_filter.mp hr).2
    have him : s.image c = univ.erase k := by
      have hsub := image_subset_image (f := c) hrs
      rw [hri] at hsub
      by_cases hk : k ∈ s.image c
      · apply (hmiss _).elim
        apply eq_univ_of_forall
        intro j
        by_cases h : j = k
        · rwa [h]
        exact hsub (mem_erase.mpr ⟨h, mem_univ _⟩)
      apply Subset.antisymm _ hsub
      intro j hj
      exact mem_erase.mpr ⟨fun h => hk (h ▸ hj), mem_univ _⟩
    have hi : #(s.image c) + 1 = #s := by
      rw [him, card_erase_of_mem (mem_univ _), card_univ, hc]
      omega
    obtain ⟨a, ha, b, hb, hab, he, uniq⟩ := duplicates hi
    have hdel : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → s.erase x ∈ R := by
      intro x hx y hy hxy e
      refine mem_filter.mpr ⟨mem_univ _,
        ⟨hdown (erase_subset _ _) hs, ?_, ?_⟩, erase_subset _ _⟩
      · rw [card_erase_of_mem hx]
        omega
      · rw [image_erase_eq hy hxy e, him]
    have hR : R = {s.erase a, s.erase b} := by
      ext t
      constructor
      · intro ht
        obtain ⟨⟨_, htc, hti⟩, hts⟩ := (mem_filter.mp ht).2
        obtain ⟨x, hx, rfl⟩ := eq_erase_of_card hts (htc.trans hc.symm)
        rcases uniq x hx ((erase_preserves_iff hx).mp (hti.trans him.symm)) with hx' | hx'
        · simp [hx']
        · simp [hx']
      · intro ht
        rcases mem_insert.mp ht with h | h
        · exact h ▸ hdel a ha b hb hab he
        · exact mem_singleton.mp h ▸ hdel b hb a ha hab.symm he.symm
    have hne : s.erase a ≠ s.erase b := by
      intro e
      have h : a ∈ s.erase b := mem_erase.mpr ⟨hab, ha⟩
      rw [← e] at h
      exact notMem_erase _ _ h
    rw [hR, card_pair hne]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact dvd_zero _

/-- The boundary ridge has one extension. Every other relevant ridge
has two. A count of incidences modulo two forces a fully coloured set. -/
theorem parity (D : Finset A → Prop) (hdown : ∀ {r s}, r ⊆ s → D s → D r)
    (c : A → B) (k : B) (r₀ : Finset A)
    (hr₀ : D r₀) (hc₀ : #r₀ + 1 = Fintype.card B) (hi₀ : r₀.image c = univ.erase k)
    (hone : ∃! x, x ∉ r₀ ∧ D (insert x r₀))
    (htwo : ∀ r : Finset A, D r → #r + 1 = Fintype.card B → r.image c = univ.erase k →
      r ≠ r₀ → ∃ x y, x ≠ y ∧ ∀ z, (z ∉ r ∧ D (insert z r)) ↔ z = x ∨ z = y) :
    ∃ s : Finset A, D s ∧ #s = Fintype.card B ∧ s.image c = univ := by
  let S : Finset (Finset A) := {s : Finset A | D s ∧ #s = Fintype.card B}
  let R : Finset (Finset A) := {r : Finset A | D r ∧ #r + 1 = Fintype.card B ∧ r.image c = univ.erase k}
  let extn (r : Finset A) : Finset A := {z : A | z ∉ r ∧ D (insert z r)}
  have degree : ∀ r ∈ R, #{s ∈ S | r ⊆ s} = #(extn r) := by
    intro r hr
    obtain ⟨_, hrc, _⟩ := (mem_filter.mp hr).2
    symm
    apply card_bij (fun z _ => insert z r)
    · intro z hz
      obtain ⟨hn, hd⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd,
        (card_insert_of_notMem hn).trans hrc⟩, subset_insert _ _⟩
    · intro x hx y _ he
      have hm : x ∈ insert y r := he ▸ mem_insert_self x r
      exact (mem_insert.mp hm).resolve_right (mem_filter.mp hx).2.1
    · intro s hs
      obtain ⟨hs', hrs⟩ := mem_filter.mp hs
      obtain ⟨hd, hsc⟩ := (mem_filter.mp hs').2
      obtain ⟨x, hx, rfl⟩ := eq_insert_of_card hrs (hrc.trans hsc.symm)
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx, hd⟩, rfl⟩
  have h₀ : r₀ ∈ R := mem_filter.mpr ⟨mem_univ _, hr₀, hc₀, hi₀⟩
  have h₁ : #(extn r₀) = 1 := by
    obtain ⟨x, hx, hu⟩ := hone
    refine card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [extn, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu y, fun h => h.symm ▸ hx⟩
  have h₂ : 2 ∣ ∑ r ∈ R.erase r₀, #(extn r) := by
    apply dvd_sum
    intro r hr
    obtain ⟨hrn, hr'⟩ := mem_erase.mp hr
    obtain ⟨hd, hrc, hri⟩ := (mem_filter.mp hr').2
    obtain ⟨x, y, hne, hxy⟩ := htwo r hd hrc hri hrn
    have he : extn r = {x, y} := by
      ext z
      simp only [extn, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact hxy z
    rw [he, card_pair hne]
  by_contra h
  have h₃ : 2 ∣ ∑ s ∈ S, #{r ∈ R | r ⊆ s} := by
    apply dvd_sum
    intro s hs
    obtain ⟨hd, hsc⟩ := (mem_filter.mp hs).2
    have e : ({r ∈ R | r ⊆ s} : Finset (Finset A)) =
        ({r : Finset A | (D r ∧ #r + 1 = Fintype.card B ∧ r.image c = univ.erase k) ∧ r ⊆ s} : Finset (Finset A)) := by
      ext r
      simp [R]
    rw [e]
    exact deletions_even D hdown c k s hd hsc (fun hsi => h ⟨s, hd, hsc, hsi⟩)
  have h₄ : (∑ r ∈ R, #(extn r)) = ∑ s ∈ S, #{r ∈ R | r ⊆ s} := by
    rw [← sum_congr (s₁ := R) (s₂ := R) rfl degree]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := S)
      (fun r s : Finset A => r ⊆ s)
  rw [← h₄, ← add_sum_erase R (fun r => #(extn r)) h₀, h₁] at h₃
  omega

end Kirchhoff.Cascade.Brouwer
