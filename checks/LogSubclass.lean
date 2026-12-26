module

import Solution

open Kirchhoff Kirchhoff.Weights

example (p : ℝ) (hp : 1 < p) :
    ∃ T f g u, SmoothBreakdown T f g u ∧
      ∀ φ : ℝ → ℝ, BelowLog p φ → AllData φ f g :=
  belowLog_common p hp

example (p : ℝ) : Breakdown (Examples.logPower p) ↔ 1 < p :=
  logPower_breakdown_iff p

example : G1 := gevrey_G1
example : G2 := gevrey_G2

#print axioms Kirchhoff.Weights.belowLog_common
#print axioms Kirchhoff.Weights.belowLog_breakdown
#print axioms Kirchhoff.Weights.logPower_breakdown_iff
#print axioms Kirchhoff.gevrey_G1
#print axioms Kirchhoff.gevrey_G2
