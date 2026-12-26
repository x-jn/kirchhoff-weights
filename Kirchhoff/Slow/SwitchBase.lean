module

public import Kirchhoff.Slow.CutItinerary
public import Kirchhoff.Dynamics.EndpointGerms

@[expose] public section

/-!
# The two switching clocks and support embeddings

The physical frequency vector is expressed in the order of the incoming
pair and the added oscillator. The second replacement uses the already
scaled first frequency. Both supports are the specified inclusions in the
nominal active union.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade

theorem support_F (d : Bool) :
    signedSupport .F d = MarkTemplates.inclusion d 0 := by
  ext i : 1
  cases d <;> fin_cases i <;> rfl

theorem support_G (d : Bool) :
    signedSupport .G d = MarkTemplates.inclusion d 2 := by
  ext i : 1
  cases d <;> fin_cases i <;> rfl

theorem switchBase_F (ε : ℝ) :
    signedBase .F (ordering .F) ε = Cut.params (1/2000) (1001/2000) (rates ε 0) := by
  refine Prod.ext rfl ?_
  change PhysicalLift.frequencies (PhysicalLift.order .low false) 1 (18/5) 0 ε =
    ![1 * 1, (18/5) * 1, (1 + ε^2) * 1 * 1]
  rw [PhysicalLift.frequencies_low_left]
  simp

theorem switchBase_G (ε : ℝ) :
    signedBase .G (ordering .G) ε = Cut.params (1/2000) (1001/2000) (rates ε 2) := by
  refine Prod.ext rfl ?_
  change PhysicalLift.frequencies (PhysicalLift.order .high false) (18/5) 1 1 ε =
    ![(1 + ε^2) * 1 * 1, (18/5) * 1, (1 + ε^2) * (18/5) * 1]
  rw [PhysicalLift.frequencies_high_left]
  simp

end Kirchhoff.Slow.Chain.Pattern.Paired
