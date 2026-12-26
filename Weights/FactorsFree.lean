module

public import Weights.FactorsLines

@[expose] public section

/-!
# Which spectators can be varied independently of their tests?

For every marked period a suitable line exists in the smaller parameter space.
For the connection tests, precisely two switch patterns can obstruct the
argument. Their frequencies are treated by the extra tests on the chain.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Letter Cascade.Factors

variable {p K m : ℕ} [NeZero p] {i : Label}

theorem generation_ne {j : Label} (hp : 2 * K + 6 < p) (hm : m ∈ bands K i)
    (hj : j ∈ activeAt m) (h : i.1 ≠ j.1) :
    (slot p i).1 ≠ (slot p j).1 := by
  intro he
  have hmod : i.1 ≡ j.1 [MOD p] := congrArg Fin.val he
  have hw := ((mem_bands_iff ..).mp hm).1
  rw [WithinBand] at hw
  have := mem_active_generation hj
  exact h (le_antisymm (hmod.le_of_lt_add (by omega)) (hmod.symm.le_of_lt_add (by omega)))

/-- An obstruction needs two labels in the opposite family, one of them
from the spectator's own generation. -/
theorem obstruction (hp : 2 * K + 6 < p) (hm : m ∈ bands K i)
    {A : Finset Label} (hA : A ⊆ activeAt m) (hn : ¬Free p i A) :
    ∃ j ∈ A, ∃ k ∈ A, j.1 = i.1 ∧ j.2 ≠ i.2 ∧ k.1 ≠ i.1 ∧ k.2 ≠ i.2 := by
  have h1 : ∃ j ∈ A, j.1 = i.1 := by
    by_contra! hh
    apply hn
    exact ⟨_, oneGeneration_self _, fun j hj =>
      oneGeneration_other (generation_ne hp hm (hA hj) (hh j hj).symm)⟩
  have h2 : ∃ k ∈ A, k.1 ≠ i.1 ∧ k.2 ≠ i.2 := by
    by_contra! hh
    apply hn
    refine ⟨_, changeRatio_self _, fun k hk => changeRatio_other (slot_ne_active hp hm (hA hk)) ?_⟩
    by_cases h : k.1 = i.1
    · exact .inr (congrArg (Fin.ofNat p) h.symm)
    · exact .inl (hh k hk h).symm
  obtain ⟨j, hj, he⟩ := h1
  obtain ⟨k, hk, h3, h4⟩ := h2
  refine ⟨j, hj, k, hk, he, ?_, h3, h4⟩
  intro h
  exact ((mem_bands_iff ..).mp hm).2 ((Prod.ext he h : j = i) ▸ hA hj)

theorem free_mark (hp : 2 * K + 6 < p) (hm : m ∈ bands K i)
    {n : ℕ} (hn : n = m ∨ n = m + 1) : Free p i (supportAt n) := by
  have hA : supportAt n ⊆ activeAt m := by
    rcases hn with rfl|rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  by_contra h
  obtain ⟨j, hj, k, hk, he, hne, he', hne'⟩ := obstruction hp hm hA h
  simp only [supportAt, Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases i with ⟨l, _|_⟩ <;> rcases hj with rfl|rfl <;>
    rcases hk with rfl|rfl <;> simp_all

theorem free_edge_or_switch (hp : 2 * K + 6 < p) (hm : m ∈ bands K i) :
    Free p i (activeAt m) ∨ (∃ j, m = 4 * j ∧ i = (j + 1, G)) ∨
      (∃ j, m = 4 * j + 2 ∧ i = (j, F)) := by
  by_cases h : Free p i (activeAt m)
  · exact .inl h
  obtain ⟨j, hj, k, hk, he, hne, he', hne'⟩ :=
    obstruction hp hm (Finset.Subset.refl _) h
  have hi := ((mem_bands_iff ..).mp hm).2
  right
  rcases i with ⟨l, _|_⟩ <;> rcases j with ⟨r, _|_⟩ <;> rcases k with ⟨s, _|_⟩ <;>
    simp [mem_active_iff, introEdge, removeEdge] at hi hj hk he hne he' hne'
  · exact .inr ⟨l, by omega, rfl⟩
  · exact .inl ⟨s, by omega, Prod.ext (show l = s + 1 by omega) rfl⟩

def χ (z : Param p) (l : ℕ) : ℝ := factors z (slot p (l,F))

theorem periodic (z : Param p) : Function.Periodic (χ z) p := fun l =>
  congrArg (factors z) (slot_period (p := p) (l,F))

theorem family_F (z : Param p) (a f g : ℝ) (l : ℕ) :
    Ω a f g (factors z) (l, F) = a ^ l * f * χ z l := rfl

theorem family_G (z : Param p) (a f g : ℝ) (l : ℕ) :
    Ω a f g (factors z) (l, G) = a ^ l * g * (Real.exp (z none) * χ z l) :=
  congrArg (fun r => a ^ l * g * r) (common_ratio z (Fin.ofNat p l))

end Kirchhoff.Weights.Coupled
