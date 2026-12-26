module

public import Kirchhoff.Cascade.TrialFrequencies
public import Kirchhoff.Cascade.ReturnStops

@[expose] public section

/-!
# The ideal active flow in physical labels

Reading a trial table in the normalization of its generation gives the same
restored ideal trajectory as the two- or three-mode branch. At a change of
chart the target index is read from the target chart, even though the entire
trajectory is computed with the source's ambient ordering.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Trial ReturnResidual Modal Modal.Mark Factors Set

variable {N p : ℕ} [NeZero p] {w : ℕ → ℕ} {s t : Node N w}
  {x : Table N w Pair} {d : Data N w Pair}

/-- Restrict the ideal scaled frequencies to the physical active subsystem. -/
def idealRates (a : ℝ) (Ω : Label → ℝ) (s : Node N w) : ↥(activeModes s) → ℝ :=
  fun i => Ω i.val.val / a ^ gen s

def switchParams (β E a f g : ℝ) (b : Values p) (s : Node N w) :
    ReturnResidual.Parameters (Fin 3) :=
  ((β,E), triple (edgeData a f g b (edge s)))

def planarParams (β E a f g : ℝ) (b : Values p) (s : Node N w) :
    ReturnResidual.Parameters (Fin 2) :=
  ((β,E), endpoint false (edgeData a f g b (edge s)))

def switchCoords (x : Table N w Pair) (s : Node N w) (hs : edge s % 2 = 0) :
    Coords (switchOmission s) :=
  ActiveSlots.extract (profileSlot s (switchInternal s) (Trial.switch_count s hs)) (x s)

def planarCoords (x : Table N w Pair) (s : Node N w) (hs : edge s % 2 ≠ 0) :
    Coords (0 : Fin 2) :=
  ActiveSlots.extract (profileSlot s planarInternal (planar_count s hs)) (x s)

theorem realizes_switch (hx : x ∈ d.box) (s : Node N w) (hs : edge s % 2 = 0) :
    Realizes (switchEquiv s hs) x (switchCoords x s hs) :=
  realizes_profile hx (switchOmission s) (switchInternal s) (Trial.switch_count s hs)

theorem realizes_planar (hx : x ∈ d.box) (s : Node N w) (hs : edge s % 2 ≠ 0) :
    Realizes (planarEquiv s hs) x (planarCoords x s hs) :=
  realizes_profile hx 0 planarInternal (planar_count s hs)

theorem switch_rates (β E a f g : ℝ) (b : Values p) (s : Node N w) (hs : edge s % 2 = 0) :
    (switchParams β E a f g b s).2 ∘ (switchEquiv s hs).symm = idealRates a (Ω a f g b) s := by
  funext i
  simp only [switchParams, Function.comp_apply, switch_frequency a f g b s hs,
    Equiv.apply_symm_apply, idealRates]

theorem planar_rates (β E a f g : ℝ) (b : Values p) (s : Node N w) (hs : edge s % 2 ≠ 0) :
    (planarParams β E a f g b s).2 ∘ (planarEquiv s hs).symm = idealRates a (Ω a f g b) s := by
  funext i
  simp only [planarParams, Function.comp_apply, planar_frequency a f g b s hs,
    Equiv.apply_symm_apply, idealRates]

theorem switch_ideal (hx : x ∈ d.box) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 = 0) (τ : ℝ) :
    reorder (switchEquiv s hs) (ideal β E x s (idealRates a (Ω a f g b) s) τ) =
      Mark.arc (switchParams β E a f g b s, switchCoords x s hs) τ := by
  rw [← switch_rates β E a f g b s hs]
  exact (realizes_switch hx s hs).ideal_eq (switchParams β E a f g b s) τ

theorem planar_ideal (hx : x ∈ d.box) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 ≠ 0) (τ : ℝ) :
    reorder (planarEquiv s hs) (ideal β E x s (idealRates a (Ω a f g b) s) τ) =
      Mark.arc (planarParams β E a f g b s, planarCoords x s hs) τ := by
  rw [← planar_rates β E a f g b s hs]
  exact (realizes_planar hx s hs).ideal_eq (planarParams β E a f g b s) τ

theorem switch_target (h : Step s t) (hs : edge s % 2 = 0) :
    switchEquiv s hs (switchOmission t) = h.targetMark := by
  have ht : edge t % 2 = 0 := h.1 ▸ hs
  apply Subtype.ext
  rw [h.switchEquiv_val hs ht, switchEquiv, profileEquiv_omitted]
  rfl

theorem planar_target (h : Step s t) (hs : edge s % 2 ≠ 0) :
    planarEquiv s hs 0 = h.targetMark := by
  have ht : edge t % 2 ≠ 0 := h.1 ▸ hs
  apply Subtype.ext
  rw [h.planarEquiv_val hs ht, planarEquiv, profileEquiv_omitted]
  rfl

variable {β E a f g D m r l R v : ℝ} {b : Values p}

theorem switch_window (hx : x ∈ d.box) (h : Step s t) (hs : edge s % 2 = 0)
    {c : Branch (switchOmission s) (switchOmission t)}
    (hsafe : Safe c (switchParams β E a f g b s, switchCoords x s hs) D m r)
    (hl : l ≤ r - R) (hR : R ≤ r) (hv : v ≤ c.speed) :
    Window β E l D v R x h (idealRates a (Ω a f g b) s)
      (c.time (switchParams β E a f g b s, switchCoords x s hs)) := by
  rw [← switch_rates β E a f g b s hs]
  exact flight_window hsafe (realizes_switch hx s hs) h (switch_target h hs) hl hR hv

theorem planar_window (hx : x ∈ d.box) (h : Step s t) (hs : edge s % 2 ≠ 0)
    {c : Branch (0 : Fin 2) 0}
    (hsafe : Safe c (planarParams β E a f g b s, planarCoords x s hs) D m r)
    (hl : l ≤ r - R) (hR : R ≤ r) (hv : v ≤ c.speed) :
    Window β E l D v R x h (idealRates a (Ω a f g b) s)
      (c.time (planarParams β E a f g b s, planarCoords x s hs)) := by
  rw [← planar_rates β E a f g b s hs]
  exact flight_window hsafe (realizes_planar hx s hs) h (planar_target h hs) hl hR hv

theorem switch_target_kept (h : Step s t) (hs : edge s % 2 = 0) (ht : edge t % 2 = 0)
    (j : Axis (switchOmission t)) :
    (switchEquiv s hs j.val).val =
      profileSlot t (switchInternal t) (Trial.switch_count t ht) j := by
  rw [h.switchEquiv_val hs ht]
  exact profileEquiv_kept t (switchOmission t) (switchInternal t) (Trial.switch_count t ht) j

theorem planar_target_kept (h : Step s t) (hs : edge s % 2 ≠ 0) (ht : edge t % 2 ≠ 0)
    (j : Axis (0 : Fin 2)) :
    (planarEquiv s hs j.val).val = profileSlot t planarInternal (planar_count t ht) j := by
  rw [h.planarEquiv_val hs ht]
  exact profileEquiv_kept t 0 planarInternal (planar_count t ht) j

variable {ω : Mode N → ℝ} {σ : ℕ → ℝ} {H ν ε τ : ℝ}

/-- The same flight chosen continuously for the full trial supplies the
branch-specific estimates in the fixed ambient numbering. -/
theorem switch_stopped (hx : x ∈ d.box) (h : Step s t) (hs : edge s % 2 = 0)
    {c : Branch (switchOmission s) (switchOmission t)}
    (hsafe : Safe c (switchParams β E a f g b s, switchCoords x s hs) D m r)
    (he : Estimates β E H m D ν ε ω σ x s (idealRates a (Ω a f g b) s))
    (hf : Flight β E H D m ν v R ε l D ω σ x s t (idealRates a (Ω a f g b) s)
      (c.time (switchParams β E a f g b s, switchCoords x s hs)) τ)
    (hR : 0 ≤ R) (hR' : R ≤ r) (hv : v ≤ c.speed)
    (hc : tubeFactor β E H D m * ε ≤ v / 2)
    (ht : tubeFactor β E H D m * ε < ν * (v / 2) * R) :
    Stopped c (switchParams β E a f g b s) (switchCoords x s hs)
      (switchEquiv s hs) ω σ x D H m ν r ε τ := by
  rw [← switch_rates β E a f g b s hs] at he hf
  exact stopped_of_flight hsafe (realizes_switch hx s hs) he
    (congrArg Subtype.val (switch_target h hs)) hf hR hR' hv hc ht

theorem planar_stopped (hx : x ∈ d.box) (h : Step s t) (hs : edge s % 2 ≠ 0)
    {c : Branch (0 : Fin 2) 0}
    (hsafe : Safe c (planarParams β E a f g b s, planarCoords x s hs) D m r)
    (he : Estimates β E H m D ν ε ω σ x s (idealRates a (Ω a f g b) s))
    (hf : Flight β E H D m ν v R ε l D ω σ x s t (idealRates a (Ω a f g b) s)
      (c.time (planarParams β E a f g b s, planarCoords x s hs)) τ)
    (hR : 0 ≤ R) (hR' : R ≤ r) (hv : v ≤ c.speed)
    (hc : tubeFactor β E H D m * ε ≤ v / 2)
    (ht : tubeFactor β E H D m * ε < ν * (v / 2) * R) :
    Stopped c (planarParams β E a f g b s) (planarCoords x s hs)
      (planarEquiv s hs) ω σ x D H m ν r ε τ := by
  rw [← planar_rates β E a f g b s hs] at he hf
  exact stopped_of_flight hsafe (realizes_planar hx s hs) he
    (congrArg Subtype.val (planar_target h hs)) hf hR hR' hv hc ht

end Kirchhoff.Cascade.TrialArc
