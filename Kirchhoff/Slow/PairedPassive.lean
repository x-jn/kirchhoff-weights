module

public import Kirchhoff.Slow.PassivePeriod
public import Kirchhoff.Slow.TriplePaired
public import Kirchhoff.Dynamics.SignedProfiles

@[expose] public section

/-!
# The third-mode tests of the four periodic vertices

The missing oscillator at each end of a three-mode replacement has a
strictly hyperbolic transfer for the doubled physical period. The conclusion
holds at every phase of the actual periodic vertices, so it also holds at
the selected signed section marks.
-/

noncomputable section

open Function Set
open scoped Topology

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Itinerary Estimate Certificate.Symbolic
open PhysicalLift (order axis)
open ArcWord (side)
open TripleFlight (initial support times clock)
open Modal.Mark

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)
  {e : Fin 2 → ℝ}

/-- The frequency which is absent from each two-dimensional support. -/
def missing (ε : ℝ) : Fin 4 → ℝ := ![dilation ε, 1, dilation ε * (18 / 5), 18 / 5]

private def complement (j : Letter) (b : Bool) (ε : ℝ) : ℝ :=
  TripleFlight.freq (order (side j) b) (side j) (offset j) ε 2

private theorem endpoint_trace {b : Bool} {r : Route} {n : ℕ} {h : Nearby.Freq}
    (hf : Flight.active (side j) b (offset j) ε = h)
    (hN : 0 < n) (hp : Periodic (nodes w ε j r) (n:ℤ))
    (hx : Periodic (D.value j r) (n:ℤ))
    (ha : ∀ i, (D.value j r i).2 = axis b)
    (h₀ : ∀ σ, initial σ (side j) ε (D.value j r 0) =
      Modal.liftState (support σ (side j) b) (Certificate.Physical.initial (D.point j r 0)))
    (hc : clock (times (side j) (offset j) ε (D.value j r)) =
      Certificate.FlightTails.clock h (D.point j r))
    (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    2 < |Hill.trace (Hill.profile (1 / 2000) h
      (Modal.reflectPairs e (Nearby.G ((h, D.point j r 0), t))))
      (fullTime h (D.point j r) n) (complement j b ε)| := by
  have hδ : 0 ≤ offset j := by cases j <;> norm_num [offset]
  obtain ⟨_, inv⟩ := D.inverse j r
  have hs := Endpoint.signed_passive_period hδ D.choices.positive.ne' hN hp hx ha
    (D.regular j r) (D.advances j r) (WordSolvers.physical_differentiable (D.solution j) r)
    inv.kernel
  let σ := order (side j) b
  have hT := (D.triple_orbit j r).doubled_period σ (Int.natCast_pos.mpr hN) hx.eq
  dsimp only at hs
  rw [hc] at hs hT
  have hh (k : Fin 2) : TripleFlight.freq σ (side j) (offset j) ε
      (support σ (side j) b k) = h k := by
    rw [TripleFlight.freq_support, hf]
  exact Modal.passiveTransfer_trace_marked _ hh (h₀ σ) hT.1.le
    (hT.2.eq.trans (Modal.flow_zero _ _ _)) hs he t

private theorem issuer_trace (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    let h := before (dilation ε) j
    2 < |Hill.trace (Hill.profile (1 / 2000) h
      (Modal.reflectPairs e (Nearby.G ((h, D.point j .issuer 0), t))))
      (fullTime h (D.point j .issuer) (pastHits j)) (complement j false ε)| := by
  have hp : Periodic (nodes w ε j .issuer) ((pastHits j):ℤ) := by
    rw [first_code]
    exact (D.issuer_shadow j).code
  exact D.endpoint_trace j (active_before j ε) (D.issuer_shadow j).pos hp
    (D.issuer_periodic j) (fun i => by rw [D.issuer_value])
    (fun σ => D.initial_issuer j σ 0) (D.clock_issuer j) he t

private theorem receiver_trace (he : ∀ i, e i ^ 2 = 1) (t : ℝ) :
    let h := after (dilation ε) j
    2 < |Hill.trace (Hill.profile (1 / 2000) h
      (Modal.reflectPairs e (Nearby.G ((h, D.point j .receiver 0), t))))
      (fullTime h (D.point j .receiver) (futureHits w ε j)) (complement j true ε)| := by
  have hp : Periodic (nodes w ε j .receiver) ((futureHits w ε j):ℤ) := by
    rw [last_code]
    exact (D.receiver_shadow j).code
  exact D.endpoint_trace j (active_after j ε) (D.receiver_shadow j).pos hp
    (D.receiver_periodic j) (fun i => by rw [D.receiver_value])
    (fun σ => D.initial_receiver j σ 0) (D.clock_receiver j) he t

private theorem endpoints_trace (i : Fin 4) (he : ∀ k, e k ^ 2 = 1) (t : ℝ) :
    let h := freq ε i
    let a := D.endpoints i
    2 < |Hill.trace (Hill.profile (1 / 2000) h
      (Modal.reflectPairs e (Nearby.G ((h, a 0), t))))
      (fullTime h a (hits w ε i)) (missing ε i)| := by
  fin_cases i
  · have hx : missing ε 0 = complement .F false ε := by
      change dilation ε = dilation ε * 1
      rw [mul_one]
    have hu := D.issuer_trace .F he t
    rw [← hx] at hu
    exact hu
  · exact D.receiver_trace .F he t
  · exact D.issuer_trace .G he t
  · exact D.receiver_trace .G he t

include D in
/-- Strict trace inequality at any point on the signed two-mode support. -/
theorem profile_trace (i : Fin 4) (he : ∀ k, e k ^ 2 = 1) (t : ℝ) :
    2 < |Hill.trace (Hill.profile (1 / 2000) (freq ε i)
      (Modal.reflectPairs e (Nearby.atPhase (code w ε i) (freq ε i) t)))
      (Nearby.profilePeriod (code w ε i) (hits w ε i) (freq ε i)) (missing ε i)| := by
  have h := D.vertices.shadow D.choices i
  have ht := (D.choices.ready i).tested
  have hz : Nearby.entry (code w ε i) (freq ε i) = D.endpoints i 0 :=
    congrFun (h.unique _ (Planar.orbit_spec h.path ht)) 0
  rw [Nearby.profilePeriod_eq h.path ht h.code, Nearby.atPhase, hz, h.doubled_duration]
  exact D.endpoints_trace i he t

include D in
/-- The selected signed branch has the same missing-oscillator trace test
at the time returned by its own implicit section equation. -/
theorem signed_profile_trace (i : Fin 4) {b : Branch (0 : Fin 2) 0} {f : b.Family}
    {S : Nearby.Freq → ℝ} (he : ∀ k, e k ^ 2 = 1)
    (hp : Nearby.SignedProfileAt e (code w ε i) (hits w ε i) f S (freq ε i)) :
    let q := (Nearby.settings (freq ε i), f.point (Nearby.settings (freq ε i)))
    2 < |Hill.trace (Hill.profile (1 / 2000) (freq ε i) (start q)) (b.time q)
      (missing ε i)| := by
  dsimp only
  rw [hp.start_eq, hp.period]
  exact D.profile_trace i he _

end Kirchhoff.Slow.Chain.Pattern.Paired
