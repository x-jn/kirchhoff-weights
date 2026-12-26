module

public import Kirchhoff.Cascade.BandCells
public import Kirchhoff.Cascade.PassiveRoute
public import Kirchhoff.Cascade.ReturnStops
public import Kirchhoff.Cascade.ModalTransfer

@[expose] public section

/-!
# Physical reference cells of a passive band

The source and target cuts are indexed outwards from their common
central flight. Reading them in chronological order recovers the exact
passive transfer for every single cell of the connecting trajectory.
-/

noncomputable section

namespace Kirchhoff.Cascade.BandTransport

open PassiveTransfer PassiveRoute Factors

variable {p : ℕ} [NeZero p] {a f g : ℝ} {b : Values p} {E : ℕ → Piece}
  {N m j : ℕ} {w : ℕ → ℕ}

/-- Physical time on a connection with n returns included to the left. -/
def cutAt (e : Piece) (n j : ℕ) :=
  if j ≤ n then e.L (n-j) else e.R (j-(n+1))

theorem cutAt_start (e : Piece) (n : ℕ) : cutAt e n 0 = e.L n := by simp [cutAt]

theorem cutAt_end (e : Piece) (w : ℕ → ℕ) (m : ℕ) :
    cutAt e (w m) (Trial.length w m) = e.R (w (m+1)) := by
  rw [cutAt, Trial.length, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem cutAt_left (e : Piece) (n : ℕ) : cutAt e n n = e.L 0 := by simp [cutAt]

theorem cutAt_right (e : Piece) (n : ℕ) : cutAt e n (n+1) = e.R 0 := by simp [cutAt]

theorem cutAt_node (e : Piece) (s : Trial.Node N w) :
    cutAt e (w (Trial.edge s)) (Trial.index s) =
      e.cuts (decide (Trial.index s ≤ w (Trial.edge s))) (Trial.depth s) := by
  by_cases h : Trial.index s ≤ w (Trial.edge s) <;>
    simp [cutAt, Piece.cuts, Trial.depth, h]


/-- Reversal on the source side, ordinary chronological flow everywhere
else. This includes the central flight and both adjacent return cells. -/
theorem cell_physical (hc : Continuous (E m).c) (i : Label) :
    cell (route a f g b E) w i m j =
      euclidean (E m).c (localFreq a f g b m i)
        (cutAt (E m) (w m) j) (cutAt (E m) (w m) (j+1)) := by
  rcases lt_trichotomy j (w m) with h | h | h
  · simp only [cell, ite_eq_left h, route, show 2*m/2 = m by omega,
      show 2*m%2 = 0 by omega, decide_true, Piece.cuts, ite_true, euclideanSteps,
      euclidean_adjugate hc, cutAt, ite_eq_left h.le, ite_eq_left (show j+1 ≤ w m by omega),
      show w m-(j+1)+1 = w m-j by omega]
  · subst j
    rw [cell, ite_eq_right (by omega), ite_eq_left rfl, cutAt_left, cutAt_right]
    rfl
  · simp only [cell, ite_eq_right h.not_gt, ite_eq_right h.ne', route,
      show (2*m+1)/2 = m by omega, show (2*m+1)%2 ≠ 0 by omega, decide_false,
      Piece.cuts, Bool.false_eq_true, ite_false, euclideanSteps, cutAt,
      ite_eq_right (show ¬ j ≤ w m by omega), ite_eq_right (show ¬ j+1 ≤ w m by omega),
      show j+1-(w m+1) = j-(w m+1)+1 by omega]


/-- Identification with a modal trial reference. Only agreement of the
scalar coefficient on this one cell is required. -/
theorem cell_reference {ι : Type*} [Fintype ι] {β τ : ℝ} {η : ι → ℝ} {z : Modal.State ι}
    (hc : Continuous (E m).c)
    (ht : cutAt (E m) (w m) (j+1) = cutAt (E m) (w m) j + τ)
    (hp : ∀ u ∈ Set.uIcc 0 τ,
      (E m).c (cutAt (E m) (w m) j + u) = Modal.coeff β (Modal.flow β η z u)) (i : Label) :
    cell (route a f g b E) w i m j =
      Directions.ofPairOp (Modal.passiveTransfer β η z (localFreq a f g b m i) τ) := by
  rw [cell_physical hc, ht]
  have h := euclidean_eq_passiveTransfer (β := β) (η := η) (z := z)
    (s := cutAt (E m) (w m) j) (t := cutAt (E m) (w m) j + τ) hc
    (by rwa [add_sub_cancel_left]) (localFreq a f g b m i)
  rwa [add_sub_cancel_left] at h

open Trial (Node edge index activeModes activeMark)

/-- The clock used by the two endpoints of an elementary trial step. -/
def clockAt (E : ℕ → Piece) (s : Node N w) :=
  cutAt (E (edge s)) (w (edge s)) (index s)


/-- Same identity in the active coordinates of an outgoing trial cell. -/
theorem cell_ideal {β e₀ τ : ℝ} {s t : Node N w} {D : Trial.Data N w Gluing.Pair}
    {η : ↥(activeModes s) → ℝ} (hs : Trial.Step s t) (hc : Continuous (E (edge s)).c)
    (ht : clockAt E t = clockAt E s + τ)
    (hp : ∀ u ∈ Set.uIcc 0 τ, (E (edge s)).c (clockAt E s + u) =
      Modal.coeff β (TrialArc.ideal β e₀ D.ref s η u)) (i : Label) :
    cell (route a f g b E) w i (edge s) (index s) =
      Directions.ofPairOp (Modal.passiveTransfer β η
        (Modal.Mark.restore β e₀ 0 0 (activeMark s) (fun k => D.ref s k.val))
        (localFreq a f g b (edge s) i) τ) := by
  simp only [clockAt, ← hs.1, hs.2] at ht
  exact cell_reference hc ht hp i


section Reference

open Modal ReturnResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β e₀ : ℝ} {s : Node N w} {D : Trial.Data N w Gluing.Pair}
    {o : ι} {e : ι ≃ ↥(activeModes s)} {z : State ι}
    {η : ↥(activeModes s) → ℝ} {h : ι → ℝ}

/-- Restoring the omitted oscillator uses only the retained coordinates.
The two endpoint copies of the reference need not already agree. -/
theorem reference_reorder (he : e o = activeMark s) (hz : z ∈ Mark.sectionSet β e₀ o)
    (hslot : ∀ j, j ≠ o → Gluing.slot z j = D.ref s (e j).val)
    (hh : ∀ j, η (e j) = h j) (u : ℝ) :
    reorder e (TrialArc.ideal β e₀ D.ref s η u) = flow β h z u := by
  have hE : Gluing.shiftedEnergy β 0 z = e₀ + 0 := by
    simpa only [Gluing.shiftedEnergy, Modal.energy, sub_zero, add_zero] using hz.2.2
  have hr := (Gluing.recover (y := fun j => D.ref s (e j).val) hz.1 hz.2.1 hE hslot).2
  unfold TrialArc.ideal
  rw [flow_reorder e β hh, ← he]
  have hl : reorder e
      (Mark.restore β e₀ 0 0 (e o) (fun j => D.ref s j.val)) = z :=
    (Trial.restore_equiv e β e₀ 0 0 o (fun j => D.ref s j.val)).trans hr.symm
  rw [hl]

theorem reference_coeff (he : e o = activeMark s) (hz : z ∈ Mark.sectionSet β e₀ o)
    (hslot : ∀ j, j ≠ o → Gluing.slot z j = D.ref s (e j).val)
    (hh : ∀ j, η (e j) = h j) (u : ℝ) :
    Modal.coeff β (TrialArc.ideal β e₀ D.ref s η u) = Modal.coeff β (flow β h z u) := by
  rw [← coeff_reorder e, reference_reorder he hz hslot hh]


/-- A complete modal profile gives agreement with the trial reference
on each elementary arc. Independent coordinate signs do not affect the
coefficient, and the claim uses no coordinates outside the active section. -/
theorem reference_profile {q : ι → ℝ} (hq : ∀ k, q k ^ 2 = 1)
    (hc : (E (edge s)).c = profile β h z)
    (he : e o = activeMark s)
    (hz : reflectPairs q (flow β h z (clockAt E s)) ∈ Mark.sectionSet β e₀ o)
    (hslot : ∀ j, j ≠ o → Gluing.slot (reflectPairs q (flow β h z (clockAt E s))) j =
      D.ref s (e j).val)
    (hh : ∀ j, η (e j) = h j) (u : ℝ) :
    (E (edge s)).c (clockAt E s + u) =
      Modal.coeff β (TrialArc.ideal β e₀ D.ref s η u) := by
  rw [hc, profile, flow_add, reference_coeff he hz hslot hh, flow_reflect hq, coeff_reflect hq]

theorem cell_trajectory {q : ι → ℝ} {t : Node N w} {τ : ℝ}
    (hs : Trial.Step s t) (ht : clockAt E t = clockAt E s + τ)
    (hq : ∀ k, q k ^ 2 = 1) (hc : (E (edge s)).c = profile β h z)
    (he : e o = activeMark s)
    (hz : reflectPairs q (flow β h z (clockAt E s)) ∈ Mark.sectionSet β e₀ o)
    (hslot : ∀ j, j ≠ o → Gluing.slot (reflectPairs q (flow β h z (clockAt E s))) j =
      D.ref s (e j).val)
    (hh : ∀ j, η (e j) = h j) (i : Label) :
    cell (route a f g b E) w i (edge s) (index s) =
      Directions.ofPairOp (Modal.passiveTransfer β η
        (Mark.restore β e₀ 0 0 (activeMark s) (fun k => D.ref s k.val))
        (localFreq a f g b (edge s) i) τ) := by
  have hcont : Continuous (E (edge s)).c := by rw [hc]; exact profile_continuous β h z
  exact cell_ideal hs hcont ht (fun u _ => reference_profile hq hc he hz hslot hh u) i

end Reference


end Kirchhoff.Cascade.BandTransport
