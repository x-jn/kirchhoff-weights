module

public import Kirchhoff.Cascade.TrialSlots

@[expose] public section

/-!
# Physical labels on returns and central flights

The same section index represents the to-be-introduced label on the
initial half of a switch and the removed label on its final half. The
formula also distinguishes which oscillator changes at the flight.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Letter

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}

/-- The switched letter. Its value on a planar edge is unused. -/
def changingLetter (m : ℕ) : Letter := if m % 4 = 0 then F else G

/-- The label of the external pair on either side of a switch. -/
def switchedLabel (s : Node N w) : Label :=
  (if chart s = edge s then gen s + 1 else gen s, changingLetter (edge s))

theorem external_iff (s : Node N w) (i : Label) :
    i ∈ activeAt (edge s) ∧ i ∉ supportAt (chart s) ↔
      edge s % 2 = 0 ∧ i = switchedLabel s := by
  obtain ⟨l, d⟩ := i
  cases d <;> unfold switchedLabel changingLetter gen chart <;>
    split_ifs <;> simp [activeAt, supportAt] <;> omega

theorem external_intro {i : Label} (hi : i ∈ activeAt (edge s))
    (he : i ∉ supportAt (chart s)) (hs : chart s = edge s) :
    i.1 = gen s + 1 ∧ introEdge i = edge s := by
  obtain ⟨hp, rfl⟩ := (external_iff s i).mp ⟨hi, he⟩
  by_cases hm : edge s % 4 = 0 <;>
    simp [switchedLabel, hs, introEdge, changingLetter, gen, hm] <;> omega

theorem external_remove {i : Label} (hi : i ∈ activeAt (edge s))
    (he : i ∉ supportAt (chart s)) (hs : chart s = edge s + 1) :
    i.1 = gen s ∧ removeEdge i = edge s := by
  obtain ⟨hp, rfl⟩ := (external_iff s i).mp ⟨hi, he⟩
  by_cases hm : edge s % 4 = 0 <;>
    simp [switchedLabel, hs, removeEdge, changingLetter, gen, hm] <;> omega


section Profile

variable {κ : Type*} [Fintype κ]

theorem profileSlot_switchedLabel (i : κ) (h : Fintype.card κ = slotCount (edge s))
    {j : κ} (hj : j ≠ i) : (profileSlot s i h j).val = switchedLabel s :=
  ((external_iff s _).mp ⟨profileSlot_active i h j, profileSlot_external i h hj⟩).2

theorem profileSlot_switch (i : κ) (h : Fintype.card κ = slotCount (edge s))
    {j : κ} (hj : j ≠ i) : edge s % 2 = 0 :=
  ((external_iff s _).mp ⟨profileSlot_active i h j, profileSlot_external i h hj⟩).1

theorem Step.profileSlot_eq (hst : Step s t) (hc : chart s = chart t)
    (i : κ) (hs : Fintype.card κ = slotCount (edge s))
    (ht : Fintype.card κ = slotCount (edge t)) :
    profileSlot s i hs = profileSlot t i ht := by
  apply Function.Embedding.ext
  intro j
  apply Subtype.ext
  by_cases hj : j = i
  · subst j
    simp [internal, hc]
  rw [profileSlot_switchedLabel i hs hj, profileSlot_switchedLabel i ht hj]
  simp [switchedLabel, gen, hc, hst.1]

end Profile


section Ambient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Step.profileEquiv_eq (hst : Step s t) (hc : chart s = chart t)
    (o : ι) (i : {j : ι // j ≠ o})
    (hs : Fintype.card {j : ι // j ≠ o} = slotCount (edge s))
    (ht : Fintype.card {j : ι // j ≠ o} = slotCount (edge t)) (j : ι) :
    (profileEquiv s o i hs j).val = (profileEquiv t o i ht j).val := by
  by_cases hj : j = o
  · subst j
    apply Subtype.ext
    simp [omitted, hc]
  let k : {j : ι // j ≠ o} := ⟨j, hj⟩
  change (profileEquiv s o i hs k.val).val = (profileEquiv t o i ht k.val).val
  rw [profileEquiv_kept, profileEquiv_kept, hst.profileSlot_eq hc i hs ht]

end Ambient


/-- At the unique chart change the source is at the first cut and the
target at the second cut. -/
theorem Step.chart_change (hst : Step s t) (hc : chart s ≠ chart t) :
    chart s = edge s ∧ chart t = edge s + 1 ∧ index s = w (edge s) := by
  unfold chart at hc ⊢
  rw [← hst.1, hst.2] at hc ⊢
  split_ifs at hc ⊢ <;> omega

theorem Step.switch_F (hst : Step s t) (hc : chart s ≠ chart t) (hf : edge s % 4 = 0) :
    omitted t = switchedLabel s ∧ internal t = internal s ∧ switchedLabel t = omitted s := by
  obtain ⟨hs, ht, _⟩ := hst.chart_change hc
  simp [omitted, internal, switchedLabel, changingLetter, gen, hs, ht, ← hst.1, hf]
  omega

theorem Step.switch_G (hst : Step s t) (hc : chart s ≠ chart t) (hg : edge s % 4 = 2) :
    omitted t = omitted s ∧ internal t = switchedLabel s ∧ switchedLabel t = internal s := by
  obtain ⟨hs, ht, _⟩ := hst.chart_change hc
  simp [omitted, internal, switchedLabel, changingLetter, gen, hs, ht, ← hst.1, hg]
  omega

theorem Step.planar (hst : Step s t) (hp : edge s % 2 ≠ 0) :
    omitted t = omitted s ∧ internal t = internal s := by
  by_cases hc : chart s = chart t
  · simp [omitted, internal, hc]
  obtain ⟨hs, ht, _⟩ := hst.chart_change hc
  simp [omitted, internal, hs, ht]
  omega


section Permutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A switch of F exchanges the omitted and external oscillators.
A switch of G exchanges the internal and external oscillators. -/
def flightSwap (m : ℕ) (o i j : ι) : Equiv.Perm ι :=
  Equiv.swap (if m % 4 = 0 then o else i) j

theorem profile_cases (o : ι) (i j : {k : ι // k ≠ o}) (hne : j ≠ i)
    (h : Fintype.card {k : ι // k ≠ o} = slotCount (edge s)) (k : ι) :
    k = o ∨ k = i.val ∨ k = j.val := by
  by_cases hk : k = o
  · exact Or.inl hk
  right
  let l : {k : ι // k ≠ o} := ⟨k, hk⟩
  by_cases hl : l = i
  · exact Or.inl (congrArg Subtype.val hl)
  right
  have he : l = j := (slotEquiv i h).injective (Fin.ext
    ((slotEquiv_external h hl).trans (slotEquiv_external h hne).symm))
  exact congrArg Subtype.val he


theorem Step.profileEquiv_switch (hst : Step s t) (hc : chart s ≠ chart t)
    (o : ι) (i j : {k : ι // k ≠ o}) (hne : j ≠ i)
    (hs : Fintype.card {k : ι // k ≠ o} = slotCount (edge s))
    (ht : Fintype.card {k : ι // k ≠ o} = slotCount (edge t)) (k : ι) :
    (profileEquiv t o i ht k).val =
      (profileEquiv s o i hs (flightSwap (edge s) o i.val j.val k)).val := by
  have hp := profileSlot_switch i hs hne
  have hji := Subtype.val_injective.ne hne
  apply Subtype.ext
  rcases show edge s % 4 = 0 ∨ edge s % 4 = 2 by omega with hf | hg
  · obtain ⟨ho, hu, he⟩ := hst.switch_F hc hf
    rcases profile_cases o i j hne hs k with rfl | rfl | rfl <;>
      simp [flightSwap, hf, Equiv.swap_apply_of_ne_of_ne i.property hji.symm,
        profileSlot_switchedLabel i hs hne, profileSlot_switchedLabel i ht hne, ho, hu, he]
  · obtain ⟨ho, hu, he⟩ := hst.switch_G hc hg
    rcases profile_cases o i j hne hs k with rfl | rfl | rfl <;>
      simp [flightSwap, hg, Equiv.swap_apply_of_ne_of_ne i.property.symm j.property.symm,
        profileSlot_switchedLabel i hs hne, profileSlot_switchedLabel i ht hne, ho, hu, he]



/-- A planar flight can change the section number but leaves both
physical oscillators in their original positions. -/
theorem Step.profileEquiv_planar (hst : Step s t) (hp : edge s % 2 ≠ 0)
    (o : ι) (i : {k : ι // k ≠ o})
    (hs : Fintype.card {k : ι // k ≠ o} = slotCount (edge s))
    (ht : Fintype.card {k : ι // k ≠ o} = slotCount (edge t)) (k : ι) :
    (profileEquiv t o i ht k).val = (profileEquiv s o i hs k).val := by
  obtain ⟨ho, hi⟩ := hst.planar hp
  apply Subtype.ext
  by_cases hk : k = o
  · subst k
    simp [ho]
  have he : (⟨k, hk⟩ : {k : ι // k ≠ o}) = i :=
    Classical.byContradiction (fun hn => hp (profileSlot_switch i hs hn))
  rw [show k = i.val from congrArg Subtype.val he]
  simp [hi]

end Permutation

end Kirchhoff.Cascade.Trial
