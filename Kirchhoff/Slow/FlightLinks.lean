module

public import Kirchhoff.Slow.FlightFrame
public import Kirchhoff.Slow.PlanarLinks
public import Kirchhoff.Slow.ArcWord

@[expose] public section

/-!
# The two physical splittings in the four-edge pattern

The first split keeps the high frequency fixed. In the second split
the low frequency has already changed by ε². The framed fast map at
each distinguished point therefore agrees exactly with the planar
map on the corresponding incident edge.
-/

noncomputable section

open Real

namespace Kirchhoff.Slow.Chain

open Cascade ArcWord Flight
open Certificate.Symbolic

/-- Coefficient of the detuning squared on the unsplit oscillator. -/
def offset : Letter → ℝ
  | .F => 0
  | .G => 1

theorem active_before (j : Letter) (ε : ℝ) :
    active (side j) false (offset j) ε = before (dilation ε) j := by
  funext k
  cases j <;> fin_cases k <;>
    simp [active, side, surviving, offset, ν, μ, PlanarArc.index, PlanarArc.other,
      Certificate.Physical.frequencies, before, pair, dilation]

theorem active_after (j : Letter) (ε : ℝ) :
    active (side j) true (offset j) ε = after (dilation ε) j := by
  funext k
  cases j <;> fin_cases k <;>
    simp [active, side, surviving, offset, ν, μ, PlanarArc.index, PlanarArc.other,
      Certificate.Physical.frequencies, after, pair, dilation]

theorem active_pos (j : Letter) (right : Bool) (ε : ℝ) (k : Fin 2) :
    0 < active (side j) right (offset j) ε k := by
  cases j <;> cases right <;> fin_cases k <;>
    simp [active, side, surviving, offset, ν, μ, PlanarArc.index, PlanarArc.other,
      Certificate.Physical.frequencies] <;> positivity

theorem fast_before (j : Letter) (ε : ℝ) (ij : FastFlight.Label)
    {a : Coordinates.Pair} (ha : ‖a‖ ≤ Certificate.Section.radius) :
    FastFlight.T (side j) (offset j) ij (ε, a, (-(π / 2), 0)) =
      edge (Nearby.returnMap (before (dilation ε) j)) ij.1 ij.2 a := by
  rw [← active_before]
  exact FastFlight.T_axis _ _ _ _ _ (active_pos j false ε 0) ha FastFlight.unphase_issuer

theorem fast_after (j : Letter) (ε : ℝ) (ij : FastFlight.Label)
    {a : Coordinates.Pair} (ha : ‖a‖ ≤ Certificate.Section.radius) :
    FastFlight.T (side j) (offset j) ij (ε, a, 0) =
      edge (Nearby.returnMap (after (dilation ε) j)) ij.1 ij.2 a := by
  rw [← active_after]
  exact FastFlight.T_axis _ _ _ _ _ (active_pos j true ε 0) ha FastFlight.unphase_receiver

end Kirchhoff.Slow.Chain
