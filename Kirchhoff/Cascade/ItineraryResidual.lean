module

public import Kirchhoff.Cascade.ProfileDerivative
public import Kirchhoff.Cascade.CutEstimates
public import Kirchhoff.Cascade.CutWindows
public import Kirchhoff.Cascade.TrialFlight

@[expose] public section

/-!
# From a selected short flight to a row of the finite linear problem

The derivative estimates on the ideal branch are read in its physical
chart. The trial system is read through the actual profile enumeration.
A common positive velocity lower bound controls the constants on every
branch, regardless of how many times a branch is repeated.
-/

noncomputable section

namespace Kirchhoff.Cascade.ReturnResidual

open Filter Set Modal Modal.Mark Trial Trial.ProfileFlight TrialArc
open ActiveSlots (extract)
open Gluing (slot)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {o k : ι}
  {S : Type*} [Fintype S] {l : S ≃ Axis o} {d : S ≃ Axis k}
  {b : Branch o k} {a : Parameters ι} {p q : Gluing.Chart S}
  {D H m ν v r R ρ C ε u τ : ℝ}

theorem profile_of_regular (d : S ≃ Axis k)
    (h : Cut.RegularAt b a (coordinates l p) C) :
    ProfileBounds l d b a C p :=
  profile_of_direct d h.source h.flight_second h.matrix_first h.matrix_second

theorem guarded_safe {z : Params o} (h : Cut.Guard b z D m v r) :
    Safe b z D m r := by
  obtain ⟨hs,hm,hw,hd⟩ := h.safe
  exact ⟨hs, (show m ^ 2 ≤ (2*m) ^ 2 by nlinarith [sq_nonneg m]).trans hm, hw, hd⟩

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}
  {x : Table N w Pair} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {e : ι ≃ ↥(activeModes s)}

/-- Read a flight in the physical ordering of its two end sections. -/
theorem comparison_of_flight
    (hst : Step s t) (I : S)
    (hs : Fintype.card S = slotCount (edge s))
    (ht : Fintype.card S = slotCount (edge t))
    (hreal : Realizes e x (coordinates l q)) (hk : (e k).val = markMode t)
    (hsrc : ∀ i, (e (l i).val).val = profileSlot s I hs i)
    (hdst : ∀ i, (e (d i).val).val = profileSlot t I ht i)
    (hg : Cut.Guard b (a, coordinates l q) D m v r)
    (hreg : ∀ z ∈ segment ℝ p q, Cut.RegularAt b a (coordinates l z) C)
    (hv : 0 < v) (hR : 0 ≤ R) (hR' : R ≤ r)
    (hc : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 ≤ v / 2)
    (htime : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 < ν * (v / 2) * R)
    (he : Estimates a.1.1 a.1.2 H m D ν (ε ^ 2) ω σ x s (a.2 ∘ e.symm))
    (hf : Flight a.1.1 a.1.2 H D m ν v R (ε ^ 2) u D ω σ x s t
      (a.2 ∘ e.symm) (b.time (a, coordinates l q)) τ) :
    Active.Comparison C (errorCost a.1.1 a.1.2 H D m ν v)
      ε I (chart s = chart t) (transform l d b a) p q
      (extract (profileSlot t I ht) (slot (localArc a.1.1 a.1.2 ω σ x s τ))) := by
  have h := stopped_of_flight (guarded_safe hg) hreal he hk hf hR hR' hg.speed hc htime
  have hβ := he.hB.trans he.hb
  have hE : 0 ≤ a.1.2 :=
    (ShortArcs.energy_nonneg hβ _).trans (arc_energy (b.valid hg.safe.source) 0).le
  have hD : 0 ≤ D := h.duration.1.trans h.duration.2
  exact h.comparison_of_slots hst I hs ht hsrc hdst
    (fun z hz => profile_of_regular d (hreg z hz))
    (errorCost_antitone hβ hE he.hH hD he.hm he.hν hv hg.speed)


end Kirchhoff.Cascade.ReturnResidual
