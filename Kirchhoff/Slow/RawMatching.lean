module

public import Kirchhoff.Slow.RawOrbit
public import Kirchhoff.Slow.FastModel
public import Kirchhoff.Slow.HitControl

@[expose] public section

/-!
# The physical trajectories of the three matching problems

The common cutoff estimates already hold throughout the matching box.
Apply them to the unique selected solution on each route, then undo the
changes of variables on both the recurrence and its derivative.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate.Route.Input.Prepared

open Kirchhoff.Itinerary Kirchhoff.Certificate.Symbolic
open Matching Increments
open RawOrbit (Space Table raw clipped trajectory Represents)

set_option maxRecDepth 4096

variable {I : Input} {c f : ContDiffBump (0 : ℝ)} {V : FastTable}
  {T : HitTable} {ε m C J : ℝ} {F G : Table}

section Common

variable (P : I.Prepared c f V T ε m C J)

/-- All elementary coordinates after restoring the angles and the section
frames, including the non-retained hits. -/
def physical (r : Route) : ℤ → Space :=
  trajectory (P.system r) (I.path ε r) (I.base ε r) ε (P.solution r)

theorem physical_eq (r : Route) (i : ℤ) :
    P.physical r i =
      (chart (I.path ε r i) ((P.solution r).1 i + I.base ε r i),
        unphase ((P.system r).slowAt ε (P.solution r) i)) := rfl

theorem inside (r : Route) :
    RawOrbit.Inside (P.system r) (I.base ε r) c f ε (P.solution r) :=
  P.uncut r _ (P.box r)

theorem physical_inside (r : Route) (i : ℤ) :
    ‖coords (I.path ε r i) (P.physical r i).1‖ < f.rIn ∧
      ‖phase (P.physical r i).2‖ < c.rIn := by
  rw [physical_eq, coords_chart, phase_unphase]
  exact P.inside r i

theorem hit_diff (r : Route) (i : ℤ) :
    DifferentiableAt ℝ ((P.system r).hit ε i)
      ((P.system r).point ε (P.solution r) i) :=
  ((P.bounds r).jacobian_spec (P.box r) i).differentiableAt

variable (hE : I.G = edge Certificate.Physical.returnMap)
include hE

theorem centered (r : Route) :
    (P.system r).Centered ε (I.base ε r) (FastFlight.edges (I.path ε r))
      (FastFlight.full c V ε (fun i => pairStep c f T i (ε,0))) :=
  FastFlight.model_centered hE c f V T P.fits r

theorem fast_bound (hR : I.R ≤ Certificate.Section.radius) (r : Route) :
    ∃ R, ∀ i, ‖(P.system r).A i‖ ≤ R := by
  obtain ⟨R,hb⟩ := RawOrbit.nominal_bound
  refine ⟨R, fun i => ?_⟩
  change ‖fderiv ℝ (OnPath I.G (I.path ε r) i) (I.base ε r i)‖ ≤ R
  rw [hE]
  exact hb (FastFlight.edges (I.path ε r) i) (I.base ε r i)
    (((I.orbit (I.σ ε r)).1 i).trans hR)

end Common


section Return

variable (P : I.Prepared c f (FastFlight.framed F) T ε m C J)
  (hE : I.G = edge Certificate.Physical.returnMap) (hT : Represents T G ε)
include hE hT

theorem advances (r : Route) (i : ℤ) :
    P.physical r (i+1) = raw F G ε (I.path ε r i) (P.physical r i) :=
  RawOrbit.advances (P.centered hE r) hT (P.inside r) (P.solves r) i

theorem differentiable (r : Route) (i : ℤ) :
    DifferentiableAt ℝ (raw F G ε (I.path ε r i)) (P.physical r i) :=
  (RawOrbit.derivative (P.centered hE r) hT (P.inside r) (P.hit_diff r) i).differentiableAt

theorem bounded (hR : I.R ≤ Certificate.Section.radius) (r : Route) :
    ∃ R, ∀ i, ‖fderiv ℝ (raw F G ε (I.path ε r i)) (P.physical r i)‖ ≤ R := by
  obtain ⟨_,hA⟩ := P.fast_bound hE hR r
  exact RawOrbit.bounded (P.centered hE r) hT (P.inside r) (P.hit_diff r)
    ((P.bounds r).hit_bound P.small.pos.le (P.box r) hA)

/-- The complete forced difference equation is invertible in the
original coordinates. The bound may depend on ε. -/
theorem inverse (r : Route) :
    ∃ K, Bilateral.HasInverse
      (fun i => fderiv ℝ (raw F G ε (I.path ε r i)) (P.physical r i)) (fun _ => 1) K := by
  obtain ⟨_,hi⟩ := P.full_inverse r (P.box r) (P.solves r)
  exact RawOrbit.inverse (P.centered hE r) hT (P.inside r) (P.hit_diff r) hi

end Return

end Kirchhoff.Slow.Estimate.Route.Input.Prepared
