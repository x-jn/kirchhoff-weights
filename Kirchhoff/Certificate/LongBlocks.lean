module

public import Kirchhoff.Certificate.LongAdvance
public import Kirchhoff.Certificate.Blocks

@[expose] public section

/-!
# Checkpoints for the variable-order integration

A block has a fixed degree and step size. The size bound for the auxiliary
columns is recomputed at each substep. The state comparison includes the
same coordinates as in the degree-42 reference flight.
-/

namespace Kirchhoff.Certificate.LongStep

open Taylor

variable {p : Evaluator} {input output : State B} {dt : B} {full : Bool}
    {n m : ℕ} {a : State ℝ}

/-- The degree is `n` and the number of substeps is `m`. -/
def validBlock (p : Evaluator) (input output : State B) (dt : B) (full : Bool)
    (n m : ℕ) : Bool :=
  decide (Blocks.dump (stepsWith p input dt full n m) full = Blocks.dump output full)

theorem validBlock_iff :
    validBlock p input output dt full n m = true ↔
      Blocks.dump (stepsWith p input dt full n m) full = Blocks.dump output full :=
  by rw [validBlock, decide_eq_true_eq]

theorem validBlock_sound (h : validBlock p input output dt full n m = true) :
    Blocks.dump (stepsWith p input dt full n m) full = Blocks.dump output full :=
  validBlock_iff.mp h

theorem validBlock_full (h : validBlock p input output dt true n m = true) :
    stepsWith p input dt true n m = output := by
  simpa only [Blocks.read_dump_full] using congrArg Blocks.read (validBlock_sound h)

theorem mem_block (h : validBlock p input output dt full n m = true)
    (hm : (stepsWith p input dt full n m).Mem a full) : output.Mem a full :=
  Blocks.mem_of_dump_eq (validBlock_sound h) hm

/-- At the reference order the checkpoint comparisons agree at every step,
regardless of the input time or the number of steps. -/
theorem validBlock_42 (input output : State B) (dt : B) (full : Bool) (m : ℕ) :
    validBlock KernelTaylor.polynomial input output dt full 42 m =
      Blocks.validBlock input output dt full m := rfl

end Kirchhoff.Certificate.LongStep
