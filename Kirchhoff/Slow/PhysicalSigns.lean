module

public import Kirchhoff.Slow.PhysicalOrder
public import Kirchhoff.Slow.Restore
public import Kirchhoff.Dynamics.Lift

@[expose] public section

/-!
# Physical signs along an itinerary

At a return both copies of the split pair receive the same sign. The
prescription depends on the mode being split and the exit edge. The
physical orbit is recovered by multiplying the successive signs and
adding the successive positive flight times.
-/

noncomputable section

namespace Kirchhoff.Slow.PhysicalLift

open Coordinates hiding sq sq_nonneg angle gap
open Rotation Certificate.Event
open Section (Side)

def signs (σ : Order) (s : Side) (i : Fin 91) (j : Fin 3) : ℝ :=
  match s with
  | .low => ![-1, -1, highSign i.val] (σ j)
  | .high => ![highSign i.val, highSign i.val, -1] (σ j)

@[simp] theorem signs_sq (σ : Order) (s : Side) (i : Fin 91) (j : Fin 3) :
    signs σ s i j ^ 2 = 1 := by
  cases s <;> simp only [signs] <;> generalize σ j = k <;> fin_cases k <;> simp

theorem signs_order (s : Side) (right : Bool) (i : Fin 91) :
    signs (order s right) s i =
      ![-1, highSign i.val, match s with | .low => -1 | .high => highSign i.val] := by
  funext j
  cases s <;> cases right <;> fin_cases j <;> rfl

theorem pack_reflect (σ : Order) (s : Side) (i : Fin 91) (w : State) :
    pack σ (Flight.reflect s i w) = Modal.reflectPairs (signs σ s i) (pack σ w) := by
  ext j <;> cases s <;> simp only [pack, Modal.reflectPairs, signs, Flight.reflect] <;>
    generalize σ j = k <;> fin_cases k <;> simp [select]

theorem pack_restore (σ : Order) (s : Side) (i : Fin 91) (ε : ℝ) (w : State) :
    pack σ (lift ε (Flight.restore s i w)) =
      Modal.reflectPairs (signs σ s i) (pack σ (lift ε w)) := by
  rw [Flight.lift_restore, pack_reflect]

end Kirchhoff.Slow.PhysicalLift

namespace Kirchhoff.Slow.Arc

open Rotation PhysicalLift

variable {β h g δ ε T : ℝ} {z : ℝ → State}

theorem Solves.restore_flow (hz : Solves β h g δ ε z T)
    (σ : Order) (s : Section.Side) (i : Fin 91) :
    pack σ (lift ε (Flight.restore s i (z T))) = Modal.reflectPairs (signs σ s i)
      (Modal.flow β (frequencies σ h g δ ε) (pack σ (lift ε (z 0))) T) := by
  rw [pack_restore, hz.flow]

end Kirchhoff.Slow.Arc
