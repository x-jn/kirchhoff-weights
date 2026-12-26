module

public import Kirchhoff.Dynamics.MatchedGerms
public import Kirchhoff.Slow.PassageSigns
public import Kirchhoff.Slow.SampledCut

@[expose] public section

/-!
# Transferring the chosen planar crossings to the two switch sections

The same planar pair is included in different supports at the two ends.
The phase time and the independent coordinates of each prescribed mark
are preserved by the inclusion. The crossing is taken on the signed
trajectory so that the marked velocity remains positive.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Certificate.Symbolic
open Modal (flow liftState reflectPairs)
open Modal.Mark (sectionSet read Landing land)
open ArcWord (side)
open Estimate (Route)
open RawOrbit (Space)

set_option maxRecDepth 4096

abbrev signedSupport (j : Letter) (right : Bool) :=
  TripleFlight.support (ordering j) (side j) right

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)
  {e : Fin 2 → ℝ}

private theorem flow_on_support (right : Bool) (he : ∀ i, e i ^ 2 = 1) (a : Plane) (t : ℝ) :
    flow Flight.β (signedBase j (ordering j) ε).2
      (reflectPairs (liftSign j e) (liftState (signedSupport j right) (Certificate.Physical.initial a))) t =
      liftState (signedSupport j right) (reflectPairs e (Certificate.FlightTails.path
        (Flight.active (side j) right (offset j) ε) a t)) := by
  have hf : ∀ i, (signedBase j (ordering j) ε).2 (signedSupport j right i) =
      Flight.active (side j) right (offset j) ε i :=
    TripleFlight.freq_support (ordering j) (side j) right (offset j) ε
  rw [← Modal.liftState_reflect, show liftSign j e ∘ signedSupport j right = e from
    liftSign_support j e right, Modal.flow_lift _ hf, Modal.flow_reflect he]
  rfl

theorem signed_flow_issuer (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    flow Flight.β (signedBase j (ordering j) ε).2
      (signed w ε j .issuer e 0 (D.value j .issuer 0)) t =
      liftState (signedSupport j false) (reflectPairs e (Certificate.FlightTails.path
        (before (dilation ε) j) (D.point j .issuer 0) t)) := by
  rw [signed_zero, D.initial_issuer, ← active_before]
  exact flow_on_support j false he _ _

theorem signed_flow_receiver (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    flow Flight.β (signedBase j (ordering j) ε).2
      (signed w ε j .receiver e 0 (D.value j .receiver 0)) t =
      liftState (signedSupport j true) (reflectPairs e (Certificate.FlightTails.path
        (after (dilation ε) j) (D.point j .receiver 0) t)) := by
  rw [signed_zero, D.initial_receiver, ← active_after]
  exact flow_on_support j true he _ _

/-- The actual physical phase correction, together with the value of the
new coordinates and the invertibility of their differential. -/
abbrev MarkedLanding (r : Route) (right : Bool) (e : Fin 2 → ℝ) (t : ℝ)
    (μ : Modal.State (Fin 2)) : Prop :=
  ∃ θ : Space → ℝ, θ (D.value j r 0) = t ∧
    Landing (signedBase j (ordering j) ε) (signed w ε j r e 0) θ
      (signedSupport j right 0) (D.value j r 0) ∧
    (fderiv ℝ (land (signedBase j (ordering j) ε) (signed w ε j r e 0) θ
      (signedSupport j right 0)) (D.value j r 0)).IsInvertible ∧
    land (signedBase j (ordering j) ε) (signed w ε j r e 0) θ
      (signedSupport j right 0) (D.value j r 0) =
        read (signedSupport j right 0) (liftState (signedSupport j right) μ)

private theorem landing_of_support (r : Route) (right : Bool) (he : ∀ i, e i ^ 2 = 1)
    (t : ℝ) {μ : Modal.State (Fin 2)}
    (h : flow Flight.β (signedBase j (ordering j) ε).2 (signed w ε j r e 0 (D.value j r 0)) t =
      liftState (signedSupport j right) μ) (hm : μ ∈ sectionSet Flight.β Flight.level 0) :
    D.MarkedLanding j r right e t μ := by
  have hz : flow Flight.β (signedBase j (ordering j) ε).2 (signed w ε j r e 0 (D.value j r 0)) t ∈
      sectionSet Flight.β Flight.level (signedSupport j right 0) := by
    rw [h]
    simpa only [sectionSet, Set.mem_ofPred_eq, Modal.liftState_fst, Modal.liftState_snd,
      Modal.energy_liftState] using hm
  obtain ⟨θ, ht, hl, hi⟩ :=
    D.exists_landing j r (ordering j) (liftSign_sq j he) (signedSupport j right 0) t hz
  refine ⟨θ, ht, hl, hi, ?_⟩
  rw [land, ht]
  exact congrArg (read (signedSupport j right 0)) h

theorem exists_landing_issuer (he : ∀ i, e i ^ 2 = 1) (t : ℝ) {μ : Modal.State (Fin 2)}
    (hμ : μ = reflectPairs e (Certificate.FlightTails.path
      (before (dilation ε) j) (D.point j .issuer 0) t))
    (hm : μ ∈ sectionSet Flight.β Flight.level 0) :
    D.MarkedLanding j .issuer false e t μ :=
  D.landing_of_support j .issuer false he t
    ((D.signed_flow_issuer j he t).trans (congrArg _ hμ.symm)) hm

theorem exists_landing_receiver (he : ∀ i, e i ^ 2 = 1) (t : ℝ) {μ : Modal.State (Fin 2)}
    (hμ : μ = reflectPairs e (Certificate.FlightTails.path
      (after (dilation ε) j) (D.point j .receiver 0) t))
    (hm : μ ∈ sectionSet Flight.β Flight.level 0) :
    D.MarkedLanding j .receiver true e t μ :=
  D.landing_of_support j .receiver true he t
    ((D.signed_flow_receiver j he t).trans (congrArg _ hμ.symm)) hm

variable {D j} {r : Route} {right : Bool} {t : ℝ} {μ : Modal.State (Fin 2)}

/-- Match the same physical return branch as the adjacent edge, retaining
its mark in the ambient coordinates of this switch. -/
theorem MarkedLanding.endpoint (h : D.MarkedLanding j r right e t μ)
    (b : Modal.Mark.Branch (signedSupport j right 0) (signedSupport j right 0))
    (hb : (signedBase j (ordering j) ε,
      read (signedSupport j right 0) (liftState (signedSupport j right) μ)) ∈ b.source)
    (hp : 0 < b.time (signedBase j (ordering j) ε,
      read (signedSupport j right 0) (liftState (signedSupport j right) μ)))
    (hf : b.flight (signedBase j (ordering j) ε)
      (read (signedSupport j right 0) (liftState (signedSupport j right) μ)) =
      read (signedSupport j right 0) (liftState (signedSupport j right) μ)) :
    ∃ θ : Space → ℝ, θ (D.value j r 0) = t ∧
      TailCuts.Endpoint (signedBase j (ordering j) ε) (signed w ε j r e 0) θ (D.value j r 0) b ∧
      land (signedBase j (ordering j) ε) (signed w ε j r e 0) θ
        (signedSupport j right 0) (D.value j r 0) =
          read (signedSupport j right 0) (liftState (signedSupport j right) μ) := by
  obtain ⟨θ, ht, hl, hi, hq⟩ := h
  refine ⟨θ, ht, ⟨hl, hi, ?_, ?_, ?_⟩, hq⟩
  · rw [hq]
    exact hb
  · rw [hq]
    exact hp
  · rw [hq]
    exact hf

end Kirchhoff.Slow.Chain.Pattern.Paired
