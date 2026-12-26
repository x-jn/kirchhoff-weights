module

public import Kirchhoff.Cascade.EdgeTypes

@[expose] public section

/-!
# Physical labels of the active profiles

The ambient ordering along each edge is fixed. The chart changes at the
flight, with the retained coordinates on the right numbered by the cut
permutation. In the normalized clock of a shared mark, the rate of an
external slot is therefore the very rate used by the passive equation.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Letter Factors MarkTemplates Trial

variable {p N : ℕ} {σ : Type*} {w : ℕ → ℕ}

theorem covers (k : K p σ) (j : Axis k) : ∃ d i, pair k d i = j := by
  have h : ∀ u : Fin 4, ∀ j : Fin (modes u), ∃ d i, inclusion d u i = j := by decide
  exact h (phase k) j

def endpointLabel (m : ℕ) (d : Bool) (i : Fin 2) : Label :=
  if i = 0 then ((m + d.toNat + 3) / 4, F) else ((m + d.toNat + 1) / 4, G)

private theorem endpoint_label (s : Node N w) (d : Bool) (hc : chart s = edge s + d.toNat)
    (u : Fin 4) (hu : edge s % 4 = u.val) (d' : Bool) (i : Fin 2) :
    endpointLabel (edge s) d' i =
      if inclusion d' u i = inclusion d u 0 then omitted s
      else if inclusion d' u i = inclusion d u 1 then internal s else switchedLabel s := by
  cases d <;> cases d' <;> fin_cases u <;> fin_cases i <;>
    simp (config := {decide := true}) [endpointLabel, omitted, internal, switchedLabel,
      changingLetter, gen, hc, Bool.toNat_false, Bool.toNat_true] at hu ⊢ <;>
    simp_all <;> omega

variable [NeZero p] {a f g : ℝ}

theorem endpoint_local (a f g : ℝ) (b : Values p) (m : ℕ) (d : Bool) (i : Fin 2) :
    endpoint d (edgeData a f g b m) i = localFreq a f g b m (endpointLabel m d i) := by
  cases d <;> fin_cases i <;> rfl

theorem profile_card (p : ℕ) [NeZero p] (tag : ℕ → σ) (s : Node N w) (d : Bool) :
    Fintype.card {j : Axis (kind p tag s.1) // j ≠ pair (kind p tag s.1) d 0} =
      slotCount (edge s) := by
  rw [card_side, ← card_S]
  exact kind_card p tag s.1

theorem profile_label (p : ℕ) [NeZero p] (tag : ℕ → σ) (s : Node N w) (d : Bool)
    (hc : chart s = edge s + d.toNat) (d' : Bool) (i : Fin 2) :
    let k := kind p tag s.1
    (profileEquiv s (pair k d 0) (inside k d) (profile_card p tag s d)
      (pair k d' i)).val.val = endpointLabel (edge s) d' i := by
  intro k
  rw [profileEquiv_label]
  have he : edge s % 4 = (phase k).val := by
    simp only [k, kind, phase_index, Fin.val_ofNat, edge]
  exact (endpoint_label s d hc (phase k) he d' i).symm

theorem profile_frequency (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (s : Node N w) (d : Bool) (hc : chart s = edge s + d.toNat) (j : Axis (kind p tag s.1)) :
    freq a f g b (kind p tag s.1) j = localFreq a f g b (edge s)
      (profileEquiv s (pair (kind p tag s.1) d 0) (inside (kind p tag s.1) d)
        (profile_card p tag s d) j).val.val := by
  obtain ⟨d', i, rfl⟩ := covers _ j
  rw [profile_label p tag s d hc, kind, freq_index ha, endpoint_local]
  rfl


omit [NeZero p] in
/-- The ambient identification is unchanged through the central flight. -/
theorem profile_equiv_same {k : K p σ} (s t : Node N w) (hs : phase k = Fin.ofNat 4 (edge s))
    (hst : edge s = edge t) (d d' : Bool) (hds : chart s = edge s + d.toNat)
    (hdt : chart t = edge t + d'.toNat)
    (cs : Fintype.card {j : Axis k // j ≠ pair k d 0} = slotCount (edge s))
    (ct : Fintype.card {j : Axis k // j ≠ pair k d' 0} = slotCount (edge t)) (j : Axis k) :
    (profileEquiv s (pair k d 0) (inside k d) cs j).val =
      (profileEquiv t (pair k d' 0) (inside k d') ct j).val := by
  have hv : edge s % 4 = (phase k).val := by rw [hs, Fin.val_ofNat]
  obtain ⟨u, i, rfl⟩ := covers k j
  apply Subtype.ext
  rw [profileEquiv_label, profileEquiv_label]
  refine (endpoint_label s d hds (phase k) hv u i).symm.trans ?_
  rw [hst]
  exact endpoint_label t d' hdt (phase k) (hst ▸ hv) u i

omit [NeZero p] in
theorem profile_equiv_kept {k : K p σ} (s : Node N w) (d : Bool)
    (h : Fintype.card (S k) = slotCount (edge s))
    (h' : Fintype.card {j : Axis k // j ≠ pair k d 0} = slotCount (edge s)) (j : S k) :
    (profileEquiv s (pair k d 0) (inside k d) h' (axes k d j).val).val =
      profileSlot s (I k) h j := by
  simpa only [axes_internal] using Trial.ProfileFlight.profileEquiv_natural
    (axes k d) s (I k) h h' j

/-- A rate in the clock of the whole mark rather than the clock of the edge. -/
theorem mode_frequency (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (s : Node N w) (d : Bool) (hc : chart s = edge s + d.toNat)
    (j : S (kind p tag s.1)) :
    freq a f g b (kind p tag s.1) (axes (kind p tag s.1) d j).val /
        a ^ MarkTemplates.offset d (phase (kind p tag s.1)) =
      localFreq a f g b (chart s) (Active.modeAt I (kind_card p tag) s j).val := by
  have he : edge s / 4 + MarkTemplates.offset d (phase (kind p tag s.1)) = chart s / 4 := by
    rw [hc, kind, phase_index, MarkTemplates.offset, Fin.val_ofNat, edge]
    omega
  rw [profile_frequency ha f g b tag s d hc, profile_equiv_kept s d (kind_card p tag s.1)]
  unfold Active.modeAt localFreq
  rw [← he, pow_add, mul_inv, div_eq_mul_inv]
  ring

theorem freq_external (ha : 0 < a) (f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (m : ℕ) (d : Bool) (j : S (atIndex p tag m)) (hj : j ≠ I (atIndex p tag m)) :
    freq a f g b (atIndex p tag m) (axes (atIndex p tag m) d j).val /
        a ^ MarkTemplates.offset d (phase (atIndex p tag m)) =
      localFreq a f g b (m + d.toNat) (m/4 + (!d).toNat, changingLetter m) := by
  let e : Wiring.Edge (m+1) := ⟨m, by omega⟩
  let w : ℕ → ℕ := fun _ => 0
  let s : Node (m+1) w := ⟨e, ⟨d.toNat, by cases d <;> simp [length, w]⟩⟩
  have hc : chart s = edge s + d.toNat := by
    cases d <;> simp [chart, s, edge, index, w]
  have he : (Active.modeAt I (kind_card p tag) s j).val = switchedLabel s :=
    profileSlot_switchedLabel (s := s) (I (kind p tag s.1)) (kind_card p tag s.1) (j := j) hj
  refine (mode_frequency ha f g b tag s d hc j).trans ?_
  rw [he, switchedLabel, hc]
  cases d <;> simp [gen, edge, s, e]

end Kirchhoff.Cascade.EdgeTypes
