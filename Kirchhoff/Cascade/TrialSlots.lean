module

public import Kirchhoff.Cascade.ActiveSlots
public import Kirchhoff.Cascade.Schedule

@[expose] public section

/-!
# Enumeration of the physical coordinates of each active section

The section has one internal pair and, precisely on a switch, a second
pair. The index of the internal pair is fixed. Its physical label can
change during a central flight. The embeddings below identify these
coordinates with the table at a specific node.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Gluing ActiveSlots

abbrev slotCount (m : ℕ) := if m % 2 = 0 then 2 else 1
abbrev Slot (m : ℕ) := Fin (slotCount m)

def slotIndex (m : ℕ) : Slot m := ⟨0, by unfold slotCount; split <;> decide⟩

@[simp] theorem slotIndex_val (m : ℕ) : (slotIndex m).val = 0 := rfl

section Reindex

variable {κ : Type*} [Fintype κ] {m : ℕ}

/-- Reindex any profile of the prescribed size, retaining its internal
coordinate at the first position. -/
def slotEquiv (i : κ) (h : Fintype.card κ = slotCount m) : κ ≃ Slot m :=
  let f := Fintype.equivFinOfCardEq h
  f.trans (Equiv.swap (f i) (slotIndex m))

@[simp] theorem slotEquiv_internal (i : κ) (h : Fintype.card κ = slotCount m) :
    slotEquiv i h i = slotIndex m := by
  simp [slotEquiv]

theorem slotEquiv_external {i j : κ} (h : Fintype.card κ = slotCount m) (hne : j ≠ i) :
    (slotEquiv i h j).val = 1 := by
  have hn : (slotEquiv i h j).val ≠ 0 := by
    intro he
    exact hne ((slotEquiv i h).injective ((Fin.ext he).trans (slotEquiv_internal i h).symm))
  have hu := (slotEquiv i h j).isLt
  unfold slotCount at hu
  split at hu <;> omega

end Reindex


variable {N : ℕ} {w : ℕ → ℕ}

/-- Section labels in physical order before reindexing. -/
def kept (s : Node N w) : Finset Label := (activeAt (edge s)).erase (omitted s)

@[simp] theorem mem_kept (s : Node N w) (i : Label) :
    i ∈ kept s ↔ i ≠ omitted s ∧ i ∈ activeAt (edge s) := Finset.mem_erase

theorem card_kept (s : Node N w) : Fintype.card ↥(kept s) = slotCount (edge s) := by
  rw [Fintype.card_coe, kept, Finset.card_erase_of_mem (omitted_active s), active_card]
  simp only [is_switch_iff, slotCount]
  split <;> rfl

def keptInternal (s : Node N w) : ↥(kept s) :=
  ⟨internal s, (mem_kept s _).mpr ⟨internal_ne_omitted s, internal_active s⟩⟩

def keptMode (s : Node N w) : ↥(kept s) ↪ Mode N where
  toFun i := mode i.val (active_retained ((mem_kept s i.val).mp i.property).2 (edge_lt s))
  inj' := fun _ _ h => Subtype.ext (congrArg (fun i : Mode N => i.val) h)

/-- Assign the first slot to the internal label and the second to the
unique external label when the edge is a switch. -/
def activeSlot (s : Node N w) : Slot (edge s) ↪ Mode N :=
  (slotEquiv (keptInternal s) (card_kept s)).symm.toEmbedding.trans (keptMode s)


@[simp] theorem activeSlot_internal (s : Node N w) :
    (activeSlot s (slotIndex (edge s))).val = internal s := by
  change (keptMode s ((slotEquiv (keptInternal s) (card_kept s)).symm _)).val = _
  rw [← slotEquiv_internal (keptInternal s) (card_kept s), Equiv.symm_apply_apply]
  rfl

theorem activeSlot_mem (s : Node N w) (j : Slot (edge s)) :
    (activeSlot s j).val ∈ kept s :=
  ((slotEquiv (keptInternal s) (card_kept s)).symm j).property

theorem activeSlot_surj (s : Node N w) (i : Mode N) (hi : i.val ∈ kept s) :
    i ∈ Set.range (activeSlot s) := by
  let f := slotEquiv (keptInternal s) (card_kept s)
  refine ⟨f ⟨i.val, hi⟩, ?_⟩
  change keptMode s (f.symm (f _)) = i
  rw [f.symm_apply_apply]
  rfl

theorem activeSlot_internal_iff (s : Node N w) (j : Slot (edge s)) :
    (activeSlot s j).val = internal s ↔ j = slotIndex (edge s) := by
  rw [← activeSlot_internal s]
  exact Subtype.val_injective.eq_iff.trans (activeSlot s).injective.eq_iff

theorem activeSlot_external (s : Node N w) (j : Slot (edge s))
    (hj : j ≠ slotIndex (edge s)) : (activeSlot s j).val ∉ supportAt (chart s) := by
  have hne := ((mem_kept s _).mp (activeSlot_mem s j)).1
  simp [support_chart, hne, activeSlot_internal_iff, hj]


def activeModes (s : Node N w) : Finset (Mode N) :=
  Finset.univ.filter fun i => i.val ∈ activeAt (edge s)

@[simp] theorem mem_activeModes (s : Node N w) (i : Mode N) :
    i ∈ activeModes s ↔ i.val ∈ activeAt (edge s) := by simp [activeModes]

def activeMark (s : Node N w) : ↥(activeModes s) :=
  ⟨markMode s, (mem_activeModes s _).2 (omitted_active s)⟩

@[simp] theorem activeMark_val (s : Node N w) : (activeMark s).val = markMode s := rfl

theorem activeSlot_covers (s : Node N w) :
    Covers (activeSlot s) (activeModes s) (markMode s) := by
  intro i
  rw [mem_activeModes, ← Subtype.val_injective.ne_iff, markMode_val, and_comm, ← mem_kept]
  constructor
  · rintro ⟨j, rfl⟩
    exact activeSlot_mem s j
  · exact activeSlot_surj s i

theorem Step.activeModes_eq {s t : Node N w} (h : Step s t) :
    activeModes s = activeModes t := by simp [activeModes, h.1]


theorem activeModes_image (s : Node N w) :
    (activeModes s).image Subtype.val = activeAt (edge s) := by
  ext i
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_activeModes s j).mp hj
  · intro hi
    exact ⟨mode i (active_retained hi (edge_lt s)), (mem_activeModes s _).mpr hi, rfl⟩

theorem activeModes_card_eq (s : Node N w) :
    (activeModes s).card = (activeAt (edge s)).card := by
  rw [← activeModes_image s, Finset.card_image_of_injective _ Subtype.val_injective]

theorem activeModes_card (s : Node N w) : (activeModes s).card ≤ 3 := by
  rw [activeModes_card_eq, active_card]
  split <;> decide


section Profile

variable {κ : Type*} [Fintype κ] {s t : Node N w}

/-- A profile and its distinguished internal slot enumerate the physical
labels once its dimension agrees with the edge kind. -/
def profileSlot (s : Node N w) (i : κ) (h : Fintype.card κ = slotCount (edge s)) :
    κ ↪ Mode N :=
  (slotEquiv i h).toEmbedding.trans (activeSlot s)

@[simp] theorem profileSlot_internal (i : κ) (h : Fintype.card κ = slotCount (edge s)) :
    (profileSlot s i h i).val = internal s := by
  simp [profileSlot]

theorem profileSlot_internal_iff (i : κ) (h : Fintype.card κ = slotCount (edge s)) (j : κ) :
    (profileSlot s i h j).val = internal s ↔ j = i := by
  rw [← profileSlot_internal i h]
  exact Subtype.val_injective.eq_iff.trans (profileSlot s i h).injective.eq_iff

theorem profileSlot_external (i : κ) (h : Fintype.card κ = slotCount (edge s))
    {j : κ} (hj : j ≠ i) : (profileSlot s i h j).val ∉ supportAt (chart s) :=
  activeSlot_external s (slotEquiv i h j) (by
    rw [← slotEquiv_internal i h]
    exact (slotEquiv i h).injective.ne hj)


theorem profileSlot_covers (i : κ) (h : Fintype.card κ = slotCount (edge s)) :
    Covers (profileSlot s i h) (activeModes s) (markMode s) := by
  intro j
  rw [← activeSlot_covers s j]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨slotEquiv i h k, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨l, rfl⟩ := (slotEquiv i h).surjective k
    exact ⟨l, rfl⟩

theorem profileSlot_active (i : κ) (h : Fintype.card κ = slotCount (edge s)) (j : κ) :
    (profileSlot s i h j).val ∈ activeAt (edge s) :=
  (mem_activeModes s _).mp (((profileSlot_covers i h _).mp ⟨j, rfl⟩).1)

theorem profileSlot_ne_omitted (i : κ) (h : Fintype.card κ = slotCount (edge s)) (j : κ) :
    (profileSlot s i h j).val ≠ omitted s :=
  Subtype.val_injective.ne (((profileSlot_covers i h _).mp ⟨j, rfl⟩).2)


theorem Step.profile_covers (hst : Step s t) (i : κ)
    (ht : Fintype.card κ = slotCount (edge t)) :
    Covers (profileSlot t i ht) (activeModes s) (markMode t) :=
  hst.activeModes_eq.symm ▸ profileSlot_covers i ht

open Kirchhoff.Modal

/-- Supply the correction required by a local match after solving the
variational equation on the retained slots alone. -/
theorem Step.correction_of_profile (hst : Step s t) (i : κ)
    (hs : Fintype.card κ = slotCount (edge s))
    (ht : Fintype.card κ = slotCount (edge t))
    {F : Chart κ → Chart κ} {a u v : Chart κ} (hF : DifferentiableAt ℝ F a)
    {x y y' : Chart (Mode N)} {Y : State (Mode N)}
    (hlin : v - fderiv ℝ F a u = extract (profileSlot t i ht) (slot Y) - F a -
      fderiv ℝ F a (extract (profileSlot s i hs) x - a))
    (hsrc : extract (profileSlot s i hs) y = a + u)
    (hdst : extract (profileSlot t i ht) y' = F a + v) :
    ∃ C : Correction (Mode N),
      (∀ j, j ∈ C.active ↔ j.val ∈ activeAt (edge s)) ∧
      C.LinearStep (markMode s) (markMode t) x Y ∧
      C.Fixed (markMode s) (markMode t) y y' :=
  ⟨correction (profileSlot s i hs) (profileSlot t i ht) (activeModes s) F a u v,
    mem_activeModes s,
    (linear_iff _ _ (profileSlot_covers i hs) (hst.profile_covers i ht) hF).mpr hlin,
    (fixed_iff _ _ (profileSlot_covers i hs) (hst.profile_covers i ht)).mpr ⟨hsrc, hdst⟩⟩


open UniformInverse

/-- The same construction for an equation in moving frames, with a
common generation scale. This uses the output weight for the forcing. -/
theorem Step.correction_of_weighted (hst : Step s t) (i : κ)
    (hs : Fintype.card κ = slotCount (edge s))
    (ht : Fintype.card κ = slotCount (edge t))
    {F : Chart κ → Chart κ} {a : Chart κ} (hF : DifferentiableAt ℝ F a)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ℤ → Chart κ →L[ℝ] Chart κ) (P : ℤ → W ≃L[ℝ] Chart κ)
    {δ : ℝ} (hδ : 0 < δ) (k : ℤ) (hD : D k = fderiv ℝ F a)
    {x y y' : Chart (Mode N)} {Y : State (Mode N)} (u v : W)
    (hlin : v - conjugate D P k u = δ⁻¹ • (P (k+1)).symm
      (extract (profileSlot t i ht) (slot Y) - F a -
        D k (extract (profileSlot s i hs) x - a)))
    (hsrc : extract (profileSlot s i hs) y = a + δ • P k u)
    (hdst : extract (profileSlot t i ht) y' = F a + δ • P (k+1) v) :
    ∃ C : Correction (Mode N),
      (∀ j, j ∈ C.active ↔ j.val ∈ activeAt (edge s)) ∧
      C.LinearStep (markMode s) (markMode t) x Y ∧
      C.Fixed (markMode s) (markMode t) y y' := by
  refine hst.correction_of_profile i hs ht hF ?_ hsrc hdst
  rw [← hD]
  exact (unscale_iff D P hδ k u v _).mpr hlin

end Profile


section Ambient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Node N w) (o : ι) (i : {j : ι // j ≠ o})
    (h : Fintype.card {j : ι // j ≠ o} = slotCount (edge s))

/-- Include the marked oscillator when identifying the ideal active
system with the active subsystem of the full modal flow. -/
def profileMode (j : ι) : ↥(activeModes s) :=
  if hj : j = o then activeMark s
  else ⟨profileSlot s i h ⟨j, hj⟩, (mem_activeModes s _).mpr (profileSlot_active i h _)⟩

@[simp] theorem profileMode_omitted : profileMode s o i h o = activeMark s := by
  simp [profileMode]

@[simp] theorem profileMode_kept (j : {j : ι // j ≠ o}) :
    (profileMode s o i h j.val).val = profileSlot s i h j := by
  simp [profileMode, j.property]

theorem profileMode_ne {j : ι} (hj : j ≠ o) :
    profileMode s o i h j ≠ activeMark s := by
  intro he
  have hval : (profileMode s o i h (⟨j, hj⟩ : {j : ι // j ≠ o}).val).val = markMode s :=
    congrArg Subtype.val he
  rw [profileMode_kept] at hval
  exact ((profileSlot_covers i h _).mp ⟨_, hval⟩).2 rfl


theorem profileMode_bijective : Function.Bijective (profileMode s o i h) := by
  constructor
  · intro j k he
    by_cases hj : j = o
    · subst j
      rw [profileMode_omitted] at he
      exact (Classical.byContradiction fun hk => profileMode_ne s o i h hk he.symm : k = o).symm
    by_cases hk : k = o
    · subst k
      rw [profileMode_omitted] at he
      exact (profileMode_ne s o i h hj he).elim
    have hval : profileSlot s i h ⟨j, hj⟩ = profileSlot s i h ⟨k, hk⟩ := by
      rw [← profileMode_kept, ← profileMode_kept]
      exact congrArg Subtype.val he
    exact congrArg Subtype.val ((profileSlot s i h).injective hval)
  · intro j
    by_cases hj : j.val = markMode s
    · exact ⟨o, (profileMode_omitted s o i h).trans (Subtype.ext hj.symm)⟩
    obtain ⟨k, hk⟩ := (profileSlot_covers i h j.val).mpr ⟨j.property, hj⟩
    exact ⟨k.val, Subtype.ext ((profileMode_kept s o i h k).trans hk)⟩

def profileEquiv : ι ≃ ↥(activeModes s) :=
  Equiv.ofBijective (profileMode s o i h) (profileMode_bijective s o i h)

@[simp] theorem profileEquiv_omitted : profileEquiv s o i h o = activeMark s :=
  profileMode_omitted s o i h

@[simp] theorem profileEquiv_kept (j : {j : ι // j ≠ o}) :
    (profileEquiv s o i h j.val).val = profileSlot s i h j :=
  profileMode_kept s o i h j

end Ambient

end Kirchhoff.Cascade.Trial
