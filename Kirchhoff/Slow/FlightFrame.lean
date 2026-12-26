module

public import Kirchhoff.Slow.FastFlight
public import Kirchhoff.Slow.FlightPlane

@[expose] public section

/-!
# Exact end maps in the translated frames

The translation of the slow coordinates places the two distinguished
points at the left saddle and the origin. In the fast coordinates the
whole restriction to either plane is the corresponding framed planar
map at the actual frequencies.
-/

noncomputable section

open Real

namespace Kirchhoff.Slow.FastFlight

open Certificate.Symbolic Increments
open Section (Side)
open PhysicalLift (axis)

@[simp] theorem unphase_issuer : unphase (-(π / 2), 0) = axis false := by
  simp [unphase, axis]

@[simp] theorem unphase_receiver : unphase 0 = axis true := by
  simp [unphase, axis]

set_option maxRecDepth 4096 in
theorem framed_axis_of_pos (s : Side) (right : Bool) (δ ε : ℝ) (ij : Label)
    {a η : Pair} (h : 0 < Flight.active s right δ ε 0)
    (ha : chart ij.1 a ∈ Certificate.Physical.domain)
    (hq : 0 < Coordinates.sq (chart ij.1 a)) (he : unphase η = axis right) :
    framed (Flight.fast s δ) ij (ε, a, η) =
      edge (Nearby.returnMap (Flight.active s right δ ε)) ij.1 ij.2 a := by
  exact congrArg (coords ij.2) ((congrArg (fun x => Flight.fast s δ ij.1 (ε, chart ij.1 a, x)) he).trans
    (Flight.fast_axis_of_pos s right δ ε ij.1 h ha hq))

set_option maxRecDepth 4096 in
theorem framed_axis (s : Side) (right : Bool) (δ ε : ℝ) (ij : Label)
    {a η : Pair} (h : 0 < Flight.active s right δ ε 0)
    (ha : ‖a‖ ≤ Certificate.Section.radius) (he : unphase η = axis right) :
    framed (Flight.fast s δ) ij (ε, a, η) =
      edge (Nearby.returnMap (Flight.active s right δ ε)) ij.1 ij.2 a := by
  exact congrArg (coords ij.2) ((congrArg (fun x => Flight.fast s δ ij.1 (ε, chart ij.1 a, x)) he).trans
    (Flight.fast_axis s right δ ε ij.1 h (chart_inBox (i := ij.1) (z := a) ha)))

theorem T_axis (s : Side) (right : Bool) (δ ε : ℝ) (ij : Label)
    {a η : Pair} (h : 0 < Flight.active s right δ ε 0)
    (ha : ‖a‖ ≤ Certificate.Section.radius) (he : unphase η = axis right) :
    T s δ ij (ε, a, η) = edge (Nearby.returnMap (Flight.active s right δ ε)) ij.1 ij.2 a :=
  framed_axis s right δ ε ij h ha he

end Kirchhoff.Slow.FastFlight
