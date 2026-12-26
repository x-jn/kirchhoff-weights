module

public import Kirchhoff.Slow.SampledCut
public import Kirchhoff.Slow.SwitchGrid
public import Kirchhoff.Slow.PairedLimits
public import Kirchhoff.Slow.PassageSigns
public import Kirchhoff.Dynamics.MatchedGerms

@[expose] public section

/-!
# The two actual switches as nominal cuts

The displacements are sampled at doubled periods of the two signed
codes. The outgoing chart carries the reflection accumulated during the
transition. Both the physical clock and the bilateral inverse are those
of the same elementary orbit.
-/

noncomputable section

open Filter Topology BoundedContinuousFunction

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Certificate.Symbolic TailCuts
open Modal Modal.Mark
open RawOrbit (Space)

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)
  {r k : Fin 3} {bL : Branch r r} {bR : Branch k k} {φ ψ : Space → ℝ}

/-- The same marked phases can be used on adjacent connections. -/
theorem grid_nominal_at (e : Fin 2 → ℝ) (he : ∀ i, e i ^ 2 = 1)
    (hl : TailCuts.Endpoint (signedBase j (ordering j) ε)
      (signed w ε j .issuer e 0) φ (D.value j .issuer 0) bL)
    (hr : TailCuts.Endpoint (signedBase j (ordering j) ε)
      (signed w ε j .receiver (nextSign w ε j e) 0) ψ (D.value j .receiver 0) bR)
    (htl : bL.time (signedBase j (ordering j) ε,
      land (signedBase j (ordering j) ε) (signed w ε j .issuer e 0) φ r (D.value j .issuer 0)) =
        fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j))
    (htr : bR.time (signedBase j (ordering j) ε,
      land (signedBase j (ordering j) ε) (signed w ε j .receiver (nextSign w ε j e) 0)
        ψ k (D.value j .receiver 0)) =
        fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j))
    (frame : Coords k ≃L[ℝ] Coords r) :
    ∃ s : Matching.Partition, ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal (signedBase j (ordering j) ε) x
        (land (signedBase j (ordering j) ε) (signed w ε j .issuer e 0) φ r (D.value j .issuer 0))
        (frame (land (signedBase j (ordering j) ε)
          (signed w ε j .receiver (nextSign w ε j e) 0) ψ k (D.value j .receiver 0))) ∧
      ∀ i, x i = if i ≤ 0 then
        land (signedBase j (ordering j) ε) (signed w ε j .issuer e 0) φ r
          (D.value j .connecting (s.start i))
      else frame (land (signedBase j (ordering j) ε)
        (signed w ε j .receiver (nextSign w ε j e) 0) ψ k
          (D.value j .connecting (s.start i))) := by
  obtain ⟨_,hi⟩ := D.inverse j .connecting
  obtain ⟨_,hb⟩ := WordSolvers.physical_bounded (D.solution j) .connecting
  have hs := D.hitGerms j .connecting (ordering j) (liftSign_sq j he)
  have ht := fun i => SignedGerms.duration_pos (D.good j .connecting i)
  have hd := WordSolvers.physical_differentiable (D.solution j) .connecting
  refine (D.grid j).nominal_at (y := D.value j .connecting)
    (X := signed w ε j .connecting e) (τ := fun _ => SignedGerms.τ (ArcWord.side j) (offset j) ε)
    ?_ ?_ ?_ ?_ hl hr ht ?_ ?_ hs hd hi hb (signedBase_pos j (ordering j) ε k) frame
  · simpa only [add_zero] using! D.issuer_window j 0
  · simpa only [add_zero] using! D.receiver_window j 0
  · filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
    exact D.incoming_signed j e hn
  · filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
    exact D.outgoing_signed j e hn
  · rw [htl]
    exact D.issuer_elapsed j
  · rw [htr]
    exact D.receiver_elapsed j

/-- A nominal cut using the two prescribed full returns. -/
theorem grid_nominal (e : Fin 2 → ℝ) (he : ∀ i, e i ^ 2 = 1)
    (hl : TailCuts.Endpoint (signedBase j (ordering j) ε)
      (signed w ε j .issuer e 0) φ (D.value j .issuer 0) bL)
    (hr : TailCuts.Endpoint (signedBase j (ordering j) ε)
      (signed w ε j .receiver (nextSign w ε j e) 0) ψ (D.value j .receiver 0) bR)
    (htl : bL.time (signedBase j (ordering j) ε,
      land (signedBase j (ordering j) ε) (signed w ε j .issuer e 0) φ r (D.value j .issuer 0)) =
        fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j))
    (htr : bR.time (signedBase j (ordering j) ε,
      land (signedBase j (ordering j) ε) (signed w ε j .receiver (nextSign w ε j e) 0)
        ψ k (D.value j .receiver 0)) =
        fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j))
    (frame : Coords k ≃L[ℝ] Coords r) :
    ∃ fly : Branch r k, ∃ x : ℤ →ᵇ Coords r,
      (Cut.mk bL fly bR frame).Nominal (signedBase j (ordering j) ε) x
        (land (signedBase j (ordering j) ε) (signed w ε j .issuer e 0) φ r (D.value j .issuer 0))
        (frame (land (signedBase j (ordering j) ε)
          (signed w ε j .receiver (nextSign w ε j e) 0) ψ k (D.value j .receiver 0))) := by
  obtain ⟨_,fly,x,hx,_⟩ := D.grid_nominal_at j e he hl hr htl htr frame
  exact ⟨fly,x,hx⟩

end Kirchhoff.Slow.Chain.Pattern.Paired
