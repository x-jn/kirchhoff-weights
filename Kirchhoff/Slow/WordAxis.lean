module

public import Kirchhoff.Slow.WordMatching
public import Kirchhoff.Slow.FlightLinks
public import Kirchhoff.Slow.JointBounds

@[expose] public section

/-!
# Global invariance of the two distinguished axes

All points in the support of the fast cutoff lie in the physical
domain of the planar flight. Outside that support the increment is
identically zero. Thus a slow point on the distinguished axis stays
fixed even when an arbitrary fast deviation is used during matching.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers.Cutoff

open Kirchhoff.Itinerary Kirchhoff.Cascade
open Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Estimate Chain Increments

variable {h : AllRows} {j : Letter} (b : Cutoff h j)
  {ε m C J : ℝ}

set_option maxRecDepth 4096

theorem table_axis (right : Bool) {a : Plane} (i : Node) (ha : ‖a‖ ≤ b.f.rOut) :
    slowTable j (offset j) i (ε, a) (PhysicalLift.axis right) = 0 := by
  obtain ⟨hd,hq⟩ := b.domain i a ha
  have hf := Flight.flight_axis_of_pos (ArcWord.side j) right (offset j) ε
    (active_pos j right ε 0) hd hq
  change Flight.increment (ArcWord.side j) (offset j)
    (ε, chart i a, PhysicalLift.axis right) = 0
  rw [hf.increment_eq]
  apply hf.solves.integrated_plane
  cases right <;> simp [Flight.onAxis, PhysicalLift.axis]

theorem centered_axis (right : Bool) {q : Plane} (he : unphase q = PhysicalLift.axis right)
    (σ : ℤ → Word) (a : ℤ → Plane) (ε : ℝ) (i : ℤ) (z : Plane) :
    centeredStep b.c b.f (slowTable j (offset j)) σ a ε i (z,q) = 0 := by
  rcases le_or_gt ‖z + a i‖ b.f.rOut with hz | hz
  · have hi := b.table_axis (ε := ε) right (labels σ i) hz
    simp only [centeredStep, pairStep, cutTable, clip, translated, zero_add, he, hi,
      map_zero, smul_zero]
  · exact pairStep_outer_fast (x := (z + a i, q)) hz

variable (P : (input h j).Prepared b.c b.f
  (fastTable j (offset j)) (slowTable j (offset j)) ε m C J)

theorem issuer_zero (i : ℤ) (z : Plane) :
    (P.system .issuer).B i (z, Pendulum.left) = 0 :=
  b.centered_axis false FastFlight.unphase_issuer
    ((input h j).σ ε .issuer) ((input h j).base ε .issuer) ε i z

theorem receiver_zero (i : ℤ) (z : Plane) :
    (P.system .receiver).B i (z, 0) = 0 :=
  b.centered_axis true FastFlight.unphase_receiver
    ((input h j).σ ε .receiver) ((input h j).base ε .receiver) ε i z

end Kirchhoff.Slow.WordSolvers.Cutoff
