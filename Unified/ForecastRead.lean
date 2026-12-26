module

public import Unified.ForecastFrame
public import Unified.ForecastDrift

@[expose] public section

/-!
# Two readings of the shared middle

The new model keeps the previous energy and exactly the coordinates
in the old set. All omitted passive coordinates are zero, including
at the first node. The section coordinate at a node uses its own mark,
independently of the period used by the auxiliary update.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Finset

variable {ι : Type*} {b : Scale ι} {P Q : Parameter → Orbit ι} {t : State ι}
    {I J : Finset ι} {i : ι} {D : ℝ}

section
variable [DecidableEq ι]

def retain (I : Finset ι) (t : State ι) : State ι :=
  ⟨fun i => if i ∈ I then t.z i else 0,t.energy⟩

@[simp] theorem retain_energy (I : Finset ι) (t : State ι) :
    (retain I t).energy = t.energy := rfl

theorem retain_old (hi : i ∈ I) (t : State ι) : (retain I t).z i = t.z i :=
  ite_eq_left hi

theorem retain_new (hi : i ∉ I) (t : State ι) : (retain I t).z i = 0 :=
  ite_eq_right hi

theorem trajectory_new (hi : i ∉ b.old) (P Q : Parameter → Orbit ι)
    (t : State ι) (n r : ℕ) :
    (trajectory b P Q (retain b.old t) n r).z i = 0 := by
  cases r with
  | zero => rw [trajectory_zero,retain_new hi]
  | succ r => rw [trajectory_step,step_new hi]

theorem retain_parameter (I : Finset ι) (β : ℝ) (t : State ι) :
    parameter I β (retain I t) = parameter I β t := by
  have h (f : ℝ × ℝ → ℝ) : component I f (retain I t).z = component I f t.z :=
    sum_congr rfl (fun i hi => by rw [retain_old hi])
  rw [parameter,retain_energy,h,h]
  rfl

theorem at_middle (β : ℝ) (hI : I ⊆ J)
    (ht : ∑ i ∈ J, ‖t.z i‖ ^ 2 ≤ 1)
    (hD : ∑ i ∈ J \ I, ‖t.z i‖ ^ 2 ≤ D) :
    ‖parameter I β (retain I t) - parameter J β t‖ ≤ (3 + |β|) * D :=
  parameter_jump β hI (fun _ hi => retain_old hi t) rfl ht hD

/-- The initial active coordinate is computed from the new reading.
The section index is the signed location r−n on the new edge. -/
def activeAtNode {Y : Type*} (sectionPoint : ℤ → Parameter → Y)
    (b : Scale ι) (P Q : Parameter → Orbit ι) (t : State ι) (n r : ℕ) : Y :=
  sectionPoint ((r:ℤ) - n) (params b P Q (retain b.old t) n r)

@[simp] theorem activeAtNode_flight {Y : Type*} (sectionPoint : ℤ → Parameter → Y)
    (b : Scale ι) (P Q : Parameter → Orbit ι) (t : State ι) (n : ℕ) :
    activeAtNode sectionPoint b P Q t n n =
      sectionPoint 0 (natural b P (retain b.old t) n) := by
  rw [activeAtNode,sub_self,params,qAt_eq _ _ _ _ le_rfl]
  rfl

end
end Kirchhoff.Unified.Forecast
