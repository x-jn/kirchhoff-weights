module

public import Kirchhoff.Slow.WordSolvers
public import Kirchhoff.Slow.CodedMatching

@[expose] public section

/-!
# Certified planar input for block matching

The same section orbit in its local rectangle frames defines the
unperturbed map, the fast inverse, and the arc evaluations. The associated
pendulum coefficients and both end sequences are therefore fixed before
choosing any cutoffs for the perturbed system.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Kirchhoff.Itinerary Kirchhoff.Cascade
open Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Chain Matching Estimate

variable (h : AllRows) (j : Letter)

theorem params_eq (w : Bool) :
    params (α h j) (L h j) (β h j) (H h j) w =
      (rate h j (select j w), amplitude h j (select j w)) := by
  cases w <;> rfl

theorem route_solver (r : Route) :
    ∃ G : SolutionOperator
      (Route.derivative (α h j) (L h j) (β h j) (H h j) (plan h j).p r),
      ‖G.op‖ ≤ bound h := by
  have hK := slow_le h j
  cases r with
  | connecting => exact ⟨(plan h j).solver, (plan h j).norm_le.trans hK⟩
  | issuer => exact ⟨(plan h j).pastSolver, (plan h j).past_le.trans hK⟩
  | receiver => exact ⟨(plan h j).futureSolver, (plan h j).future_le.trans hK⟩

/-- All the data for one of the two replacements, including its three
linear inverses and a common operator norm bound. -/
def input : Route.Input where
  W := select j
  α := α h j
  L := L h j
  β := β h j
  H := H h j
  p := (plan h j).p
  α_pos := α_pos h j
  L_pos := L_pos h j
  β_pos := β_pos h j
  L_lt_H := L_lt_H h j
  connection := (plan h j).connection
  R := Section.radius
  γ := Table.rate
  G := edge Physical.returnMap
  s := Symbolic.scale
  valid := Symbolic.valid h.raw_bounds
  a := frameOrbit h
  orbit := frameOrbit_spec h
  C w i := arcC h j (Physical.cycleNode (select j w) i)
  D w i := arcD h j (Physical.cycleNode (select j w) i)
  shear w := by rw [params_eq]; exact (word_sums h j _).1
  action w := by rw [params_eq]; exact (word_sums h j _).2
  K := bound h
  K_pos := bound_pos h
  fast σ := (solvers h j σ).1
  slow := route_solver h j


end Kirchhoff.Slow.WordSolvers
