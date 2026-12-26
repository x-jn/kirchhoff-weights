module

public import Kirchhoff.Slow.PhysicalLift
public import Kirchhoff.Slow.Section

@[expose] public section

/-!
# Numbering at a distinguished plane

The active low and high pairs are placed first, followed by the absent
pair. The choice of the active member of the split pair is fixed once at
the chosen endpoint, even when evaluating a nearby point off that plane.
-/

noncomputable section

open Real

namespace Kirchhoff.Slow.PhysicalLift

open Coordinates hiding sq sq_nonneg angle gap
open Rotation

def order : Section.Side → Bool → Order
  | .low, false => Equiv.swap 1 2
  | .low, true => Equiv.swap 0 1 * Equiv.swap 1 2
  | .high, false => Equiv.swap 1 2 * Equiv.swap 0 1
  | .high, true => Equiv.swap 0 2

theorem order_low_left : ⇑(order .low false) = ![0, 2, 1] := by
  funext i
  fin_cases i <;> rfl

theorem order_low_right : ⇑(order .low true) = ![1, 2, 0] := by
  funext i
  fin_cases i <;> rfl

theorem order_high_left : ⇑(order .high false) = ![2, 0, 1] := by
  funext i
  fin_cases i <;> rfl

theorem order_high_right : ⇑(order .high true) = ![2, 1, 0] := by
  funext i
  fin_cases i <;> rfl

/-- Distinguished slow data specifying the active pair. -/
def axis : Bool → Pair
  | false => (0, 0)
  | true => (π / 2, 0)

theorem pack_axis (s : Section.Side) (right : Bool) (ε x : ℝ) (Y : Pair) :
    pack (order s right) (lift ε (Section.state s (Y, axis right) x)) =
      (![x, Y.1, 0], ![0, Y.2, 0]) := by
  ext i <;> cases s <;> cases right <;> simp only [lift, Section.state, axis, left_plane,
    right_plane, pack] <;> fin_cases i <;> rfl

theorem frequencies_low_left (h g δ ε : ℝ) :
    frequencies (order .low false) h g δ ε = ![h, g + ε ^ 2 * δ, (1 + ε ^ 2) * h] := by
  funext i
  fin_cases i <;> rfl

theorem frequencies_low_right (h g δ ε : ℝ) :
    frequencies (order .low true) h g δ ε = ![(1 + ε ^ 2) * h, g + ε ^ 2 * δ, h] := by
  funext i
  fin_cases i <;> rfl

theorem frequencies_high_left (h g δ ε : ℝ) :
    frequencies (order .high false) h g δ ε = ![g + ε ^ 2 * δ, h, (1 + ε ^ 2) * h] := by
  funext i
  fin_cases i <;> rfl

theorem frequencies_high_right (h g δ ε : ℝ) :
    frequencies (order .high true) h g δ ε = ![g + ε ^ 2 * δ, (1 + ε ^ 2) * h, h] := by
  funext i
  fin_cases i <;> rfl

end Kirchhoff.Slow.PhysicalLift
