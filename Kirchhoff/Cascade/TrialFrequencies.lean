module

public import Kirchhoff.Cascade.SlotLabels
public import Kirchhoff.Cascade.RoundedProfile
public import Kirchhoff.Cascade.Neighborhood

@[expose] public section

/-!
# Active frequencies in the local trial charts

The ambient numbering on a switch always lists the source F and G followed
by the incoming oscillator. On an F switch the omitted index changes from
zero to two at the flight. On a G switch the internal index changes from one
to two. In both cases the ambient numbering stays fixed throughout the edge.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Letter Factors Frequencies

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}

theorem profileEquiv_label {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Node N w) (o : ι) (i : {j : ι // j ≠ o})
    (h : Fintype.card {j : ι // j ≠ o} = slotCount (edge s)) (j : ι) :
    (profileEquiv s o i h j).val.val =
      if j = o then omitted s else if j = i.val then internal s else switchedLabel s := by
  by_cases ho : j = o
  · subst j
    rw [profileEquiv_omitted, ite_eq_left rfl]
    rfl
  rw [ite_eq_right ho, show (profileEquiv s o i h j).val = profileSlot s i h ⟨j, ho⟩
    from profileEquiv_kept s o i h ⟨j, ho⟩]
  by_cases hi : j = i.val
  · rw [ite_eq_left hi, show (⟨j, ho⟩ : {j : ι // j ≠ o}) = i from Subtype.ext hi]
    exact profileSlot_internal i h
  rw [ite_eq_right hi]
  exact profileSlot_switchedLabel i h (fun e => hi (congrArg Subtype.val e))

/-- The source F, the source G and the sole newly introduced oscillator. -/
def switchLabels (m : ℕ) : Fin 3 → Label :=
  ![((m+3)/4,F), ((m+1)/4,G),
    if Fin.ofNat 4 m = 0 then ((m+1+3)/4,F) else ((m+1+1)/4,G)]

def switchOmission (s : Node N w) : Fin 3 :=
  if chart s = edge s then 0 else if edge s % 4 = 0 then 2 else 0

def switchInternal (s : Node N w) : {j : Fin 3 // j ≠ switchOmission s} :=
  ⟨if chart s = edge s then 1 else if edge s % 4 = 0 then 1 else 2,
    by unfold switchOmission; split_ifs <;> decide⟩

theorem switch_count (s : Node N w) (hs : edge s % 2 = 0) :
    Fintype.card {j : Fin 3 // j ≠ switchOmission s} = slotCount (edge s) := by
  simp [slotCount, hs]

def switchEquiv (s : Node N w) (hs : edge s % 2 = 0) : Fin 3 ≃ ↥(activeModes s) :=
  profileEquiv s (switchOmission s) (switchInternal s) (switch_count s hs)

theorem switchEquiv_label (s : Node N w) (hs : edge s % 2 = 0) (j : Fin 3) :
    (switchEquiv s hs j).val.val = switchLabels (edge s) j := by
  rw [switchEquiv, profileEquiv_label]
  have hc : chart s = edge s ∨ chart s = edge s + 1 := by
    unfold chart
    split <;> simp
  have hm : edge s % 4 = 0 ∨ edge s % 4 = 2 := by omega
  rcases hc with hc | hc <;> rcases hm with hm | hm <;> fin_cases j <;>
    simp [switchOmission, switchInternal, switchLabels, omitted, internal, switchedLabel,
      changingLetter, gen, hc, Nat.dvd_iff_mod_eq_zero, hm] <;> omega

/-- The planar subsystem always uses its two source oscillators. -/
def planarLabels (m : ℕ) : Fin 2 → Label := ![((m+3)/4,F), ((m+1)/4,G)]

def planarInternal : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩

theorem planar_count (s : Node N w) (hs : edge s % 2 ≠ 0) :
    Fintype.card {j : Fin 2 // j ≠ 0} = slotCount (edge s) := by
  simp [slotCount, hs]

def planarEquiv (s : Node N w) (hs : edge s % 2 ≠ 0) : Fin 2 ≃ ↥(activeModes s) :=
  profileEquiv s 0 planarInternal (planar_count s hs)

theorem planarEquiv_label (s : Node N w) (hs : edge s % 2 ≠ 0) (j : Fin 2) :
    (planarEquiv s hs j).val.val = planarLabels (edge s) j := by
  rw [planarEquiv, profileEquiv_label]
  have hc : chart s = edge s ∨ chart s = edge s + 1 := by
    unfold chart
    split <;> simp
  fin_cases j <;> simp [planarInternal, planarLabels, omitted, internal] <;> omega

/-- Local labels in the ambient system do not change at a switch flight. -/
theorem Step.switchEquiv_val (hst : Step s t) (hs : edge s % 2 = 0)
    (ht : edge t % 2 = 0) (j : Fin 3) :
    (switchEquiv s hs j).val = (switchEquiv t ht j).val := by
  apply Subtype.ext
  rw [switchEquiv_label, switchEquiv_label, hst.1]

theorem Step.planarEquiv_val (hst : Step s t) (hs : edge s % 2 ≠ 0)
    (ht : edge t % 2 ≠ 0) (j : Fin 2) :
    (planarEquiv s hs j).val = (planarEquiv t ht j).val := by
  apply Subtype.ext
  rw [planarEquiv_label, planarEquiv_label, hst.1]

/-- Exact frequency identification for any scaled family, in particular
the family obtained by rounding once in the physical time variable. -/
theorem switch_data (ν : ℕ → Label → ℝ) (s : Node N w) (hs : edge s % 2 = 0) :
    triple (Profile.data ν (edge s)) =
      fun j => ν (gen s) (switchEquiv s hs j).val.val := by
  funext j
  rw [switchEquiv_label]
  fin_cases j
  · rfl
  · rfl
  · by_cases hm : 4 ∣ edge s <;> simp [triple, Profile.data, switchLabels, gen, hm]

theorem planar_data (ν : ℕ → Label → ℝ) (s : Node N w) (hs : edge s % 2 ≠ 0) :
    endpoint false (Profile.data ν (edge s)) =
      fun j => ν (gen s) (planarEquiv s hs j).val.val := by
  funext j
  rw [planarEquiv_label]
  fin_cases j <;> rfl

variable {p : ℕ} [NeZero p] {a f g : ℝ} {b : Values p}

theorem switch_frequency (a f g : ℝ) (b : Values p) (s : Node N w) (hs : edge s % 2 = 0) :
    triple (edgeData a f g b (edge s)) =
      fun j => Ω a f g b (switchEquiv s hs j).val.val / a ^ gen s := by
  change triple (Profile.data (fun j i => (a^j)⁻¹ * Ω a f g b i) (edge s)) = _
  rw [switch_data _ s hs]
  simp only [inv_mul_eq_div]

theorem planar_frequency (a f g : ℝ) (b : Values p) (s : Node N w) (hs : edge s % 2 ≠ 0) :
    endpoint false (edgeData a f g b (edge s)) =
      fun j => Ω a f g b (planarEquiv s hs j).val.val / a ^ gen s := by
  change endpoint false (Profile.data (fun j i => (a^j)⁻¹ * Ω a f g b i) (edge s)) = _
  rw [planar_data _ s hs]
  simp only [inv_mul_eq_div]

/-- The ideal frequency comparison required at the active components of a
trial node follows from the global scalar comparison, with the same error. -/
theorem switch_error {ν : ℕ → Label → ℝ} {d : ℕ → ℝ}
    (h : ∀ j i, |ν j i - Ω a f g b i / a ^ j| < d j)
    (s : Node N w) (hs : edge s % 2 = 0) (i : Fin 3) :
    |ν (gen s) (switchEquiv s hs i).val.val - triple (edgeData a f g b (edge s)) i| <
      d (gen s) := by
  rw [switch_frequency a f g b s hs]
  exact h _ _

theorem planar_error {ν : ℕ → Label → ℝ} {d : ℕ → ℝ}
    (h : ∀ j i, |ν j i - Ω a f g b i / a ^ j| < d j)
    (s : Node N w) (hs : edge s % 2 ≠ 0) (i : Fin 2) :
    |ν (gen s) (planarEquiv s hs i).val.val - endpoint false (edgeData a f g b (edge s)) i| <
      d (gen s) := by
  rw [planar_frequency a f g b s hs]
  exact h _ _

theorem switch_dist {ν : ℕ → Label → ℝ} {d : ℕ → ℝ}
    (h : ∀ j i, |ν j i - Ω a f g b i / a ^ j| < d j)
    (s : Node N w) (hs : edge s % 2 = 0) :
    dist (triple (Profile.data ν (edge s))) (triple (edgeData a f g b (edge s))) <
      d (gen s) := by
  have hd := (abs_nonneg _).trans_lt (h (gen s) (omitted s))
  rw [switch_data ν s hs, dist_pi_lt_iff hd]
  intro i
  rw [Real.dist_eq]
  exact switch_error h s hs i

theorem planar_dist {ν : ℕ → Label → ℝ} {d : ℕ → ℝ}
    (h : ∀ j i, |ν j i - Ω a f g b i / a ^ j| < d j)
    (s : Node N w) (hs : edge s % 2 ≠ 0) :
    dist (endpoint false (Profile.data ν (edge s))) (endpoint false (edgeData a f g b (edge s))) <
      d (gen s) := by
  have hd := (abs_nonneg _).trans_lt (h (gen s) (omitted s))
  rw [planar_data ν s hs, dist_pi_lt_iff hd]
  intro i
  rw [Real.dist_eq]
  exact planar_error h s hs i

/-- Reference chart order with omitted oscillator first and internal one second. -/
def chartInternal : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩

theorem chart_count (s : Node N w) (hs : edge s % 2 = 0) :
    Fintype.card {j : Fin 3 // j ≠ 0} = slotCount (edge s) := by
  simp [slotCount, hs]

/-- Return the ambient oscillator index of each chart entry. -/
def chartToAmbient (s : Node N w) : Equiv.Perm (Fin 3) :=
  if chart s = edge s then Equiv.refl _ else flightSwap (edge s) 0 1 2

theorem chartToAmbient_omitted (s : Node N w) :
    chartToAmbient s 0 = switchOmission s := by
  unfold chartToAmbient switchOmission flightSwap
  split_ifs <;> decide

theorem chartToAmbient_internal (s : Node N w) :
    chartToAmbient s 1 = (switchInternal s).val := by
  simp only [chartToAmbient, switchInternal, flightSwap]
  split_ifs <;> decide

theorem chartToAmbient_eq (s : Node N w) (hs : edge s % 2 = 0) (j : Fin 3) :
    profileEquiv s 0 chartInternal (chart_count s hs) j =
      switchEquiv s hs (chartToAmbient s j) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [switchEquiv, profileEquiv_label, profileEquiv_label,
    ← chartToAmbient_internal s, ← chartToAmbient_omitted s]
  simp only [chartInternal, (chartToAmbient s).injective.eq_iff]
  rfl

theorem Step.chartToAmbient_flight (hst : Step s t) (hc : chart s ≠ chart t) :
    chartToAmbient s = Equiv.refl _ ∧ chartToAmbient t = flightSwap (edge s) 0 1 2 := by
  obtain ⟨hs, ht, _⟩ := hst.chart_change hc
  simp [chartToAmbient, hs, ht, ← hst.1]

theorem chart_data (ν : ℕ → Label → ℝ) (s : Node N w) (hs : edge s % 2 = 0) (j : Fin 3) :
    ν (gen s) (profileEquiv s 0 chartInternal (chart_count s hs) j).val.val =
      triple (Profile.data ν (edge s)) (chartToAmbient s j) := by
  rw [chartToAmbient_eq, switch_data ν s hs]

theorem chart_frequency (a f g : ℝ) (b : Values p) (s : Node N w)
    (hs : edge s % 2 = 0) (j : Fin 3) :
    Ω a f g b (profileEquiv s 0 chartInternal (chart_count s hs) j).val.val / a ^ gen s =
      triple (edgeData a f g b (edge s)) (chartToAmbient s j) := by
  rw [chartToAmbient_eq, switch_frequency a f g b s hs]

theorem chart_error {ν : ℕ → Label → ℝ} {d : ℕ → ℝ}
    (h : ∀ j i, |ν j i - Ω a f g b i / a ^ j| < d j)
    (s : Node N w) (hs : edge s % 2 = 0) (i : Fin 3) :
    |ν (gen s) (profileEquiv s 0 chartInternal (chart_count s hs) i).val.val -
      triple (edgeData a f g b (edge s)) (chartToAmbient s i)| < d (gen s) := by
  rw [chartToAmbient_eq]
  exact switch_error h s hs _

end Kirchhoff.Cascade.Trial
