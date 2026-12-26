module

public import Weights.FactorsMargins
public import Weights.PhaseProducts

@[expose] public section

/-!
# The physical endpoint vectors of a finite route

In Cascade.HalfStay an outgoing factor already includes the ideal
central flight. Removing that flight gives the vector at its source.
This avoids counting the same flight twice when using cut scores.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.BandLimit Cascade.PassiveRoute
open Finset Filter

variable {r : HalfStay.Route} {K M a b j : ℕ} {i : Label} {B A : ℝ}

open scoped Classical in
/-- Incoming image vectors are unchanged. -/
def returnVector (d : HalfStay.Data) :=
  if d.out then adjugate d.flight d.limit.v else d.limit.v

def beforeFlight (r : HalfStay.Route) (i : Label) (a : ℕ) :=
  returnVector (r.data i (2*a))

def incoming (r : HalfStay.Route) (i : Label) (m : ℕ) :=
  r.model.w i (2*m-1)

theorem return_nonzero {d : HalfStay.Data} (hd : HalfStay.Valid d) (hh : d.hyper) :
    returnVector d ≠ 0 := by
  classical
  have hv := (hd.fits.hyp hh).image
  by_cases ho : d.out
  · rw [returnVector,ite_eq_left ho]
    intro h
    apply hv
    rw [← apply_inv hd.central d.limit.v,h,map_zero]
  simpa only [returnVector,ite_eq_right ho] using hv

theorem return_even (r : HalfStay.Route) (i : Label) (a : ℕ) :
    beforeFlight r i a = adjugate (r.flight i a) (r.model.v i (2*a)) := by
  rw [beforeFlight,returnVector,ite_eq_left (show (r.data i (2*a)).out from
    show 2*a%2 = 0 by omega)]
  have he : (r.data i (2*a)).flight = r.flight i a := by
    change r.flight i (2*a/2) = _
    rw [show 2*a/2 = a by omega]
  rw [he]
  rfl

theorem return_odd (r : HalfStay.Route) (i : Label) (hj : j%2 ≠ 0) :
    returnVector (r.data i j) = r.model.v i j := by
  rw [returnVector,ite_eq_right (show ¬(r.data i j).out from hj)]
  rfl

theorem flight_action (hr : Prepared r K) (ha : a ∈ bands K i) :
    r.flight i a (beforeFlight r i a) = r.model.v i (2*a) := by
  rw [return_even,apply_inv (HalfStay.Route.flight_det hr.returns _ _ ha)]

theorem flight_score (hr : Prepared r K) (ha : a ∈ bands K i) :
    incoming r i (a+1) (r.flight i a (beforeFlight r i a)) =
      r.model.w i (2*a+1) (r.model.v i (2*a)) := by
  rw [flight_action hr ha,incoming,show 2*(a+1)-1 = 2*a+1 by omega]

def EndpointBounds (r : HalfStay.Route) (K : ℕ) (B : ℝ) : Prop :=
  ∀ i j, j/2 ∈ bands K i → r.H i (halfMark j) →
    B⁻¹ ≤ ‖returnVector (r.data i j)‖ ∧ ‖returnVector (r.data i j)‖ ≤ B ∧
    B⁻¹ ≤ ‖r.model.w i j‖ ∧ ‖r.model.w i j‖ ≤ B

theorem endpoint_bounds (hr : Prepared r K) : ∃ B : ℝ, 1 ≤ B ∧ EndpointBounds r K B := by
  have h : ∀ᶠ B : ℝ in atTop, ∀ d ∈ r.recorded K, d.hyper →
      B⁻¹ ≤ ‖returnVector d‖ ∧ ‖returnVector d‖ ≤ B ∧
      B⁻¹ ≤ ‖d.limit.w‖ ∧ ‖d.limit.w‖ ≤ B := by
    apply (eventually_all_finite hr.finite).mpr
    intro d hd
    by_cases hh : d.hyper
    · have h₀ := hr.returns.mem hd
      have hv := norm_pos_iff.mpr (return_nonzero h₀ hh)
      have hw := norm_pos_iff.mpr (h₀.fits.hyp hh).row
      filter_upwards [eventually_ge_atTop ‖returnVector d‖,eventually_ge_atTop ‖d.limit.w‖,
        eventually_ge_atTop ‖returnVector d‖⁻¹,eventually_ge_atTop ‖d.limit.w‖⁻¹]
        with B h₁ h₂ h₃ h₄ _
      exact ⟨(inv_anti₀ (inv_pos.mpr hv) h₃).trans_eq (inv_inv _),h₁,
        (inv_anti₀ (inv_pos.mpr hw) h₄).trans_eq (inv_inv _),h₂⟩
    exact Eventually.of_forall fun _ h' => (hh h').elim
  obtain ⟨B,hB,hall⟩ := ((eventually_ge_atTop 1).and h).exists
  exact ⟨B,hB,fun i j hj => hall (r.data i j) ⟨i,j,hj,rfl⟩⟩

theorem EndpointBounds.atTest (h : EndpointBounds r K B) (t : MarkTest K r.H i a b) :
    B⁻¹ ≤ ‖beforeFlight r i a‖ ∧ ‖beforeFlight r i a‖ ≤ B ∧
    B⁻¹ ≤ ‖incoming r i b‖ ∧ ‖incoming r i b‖ ≤ B := by
  have g := markTest_iff_gap.mp t
  have hv := h i (2*a) (g.covered _ le_rfl g.lt.le) g.left
  have hw := h i (2*b-1) (g.covered _ g.lt.le le_rfl) g.right
  exact ⟨hv.1,hv.2.1,hw.2.2⟩

end Kirchhoff.Weights.Phase
