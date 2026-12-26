module

public import Kirchhoff.Certificate.KernelStep

@[expose] public section

/-!
# Exact blocks of signed Taylor steps

The full checkpoint consists of eight positions, eight physical velocities
and two accumulated integrals. For a point flight only two positions and
two physical velocities enter the equations. Its other coordinates are
omitted from the comparison because no enclosure for them is asserted.
-/

namespace Kirchhoff.Certificate.Blocks

open Taylor

/-- The order of the active rows is fixed at every join. -/
def dump (u : State B) (full : Bool) : List B :=
  if full then
    [u.q 0, u.q 1, u.q 2, u.q 3, u.q 4, u.q 5, u.q 6, u.q 7,
     u.d 0, u.d 1, u.d 2, u.d 3, u.d 4, u.d 5, u.d 6, u.d 7,
     u.integ 0, u.integ 1]
  else
    [u.q 0, u.q 1, u.d 0, u.d 1]

/-- Read a full or point checkpoint. Slots omitted in a point checkpoint
are filled with zero. -/
def read (r : List B) : State B :=
  if r.length = 18 then
    ⟨fun i => r[i.val]?.getD 0, fun i => r[8 + i.val]?.getD 0,
      fun i => r[16 + i.val]?.getD 0⟩
  else
    ⟨fun i => if i.val < 2 then r[i.val]?.getD 0 else 0,
      fun i => if i.val < 2 then r[2 + i.val]?.getD 0 else 0, fun _ => 0⟩

theorem dump_length (u : State B) (full : Bool) :
    (dump u full).length = if full then 18 else 4 := by
  cases full <;> rfl

theorem read_dump_q (u : State B) {full : Bool} (i : Fin 8) (hi : active full i) :
    (read (dump u full)).q i = u.q i := by
  cases full <;> fin_cases i <;> first | rfl | simp [active] at hi

theorem read_dump_d (u : State B) {full : Bool} (i : Fin 8) (hi : active full i) :
    (read (dump u full)).d i = u.d i := by
  cases full <;> fin_cases i <;> first | rfl | simp [active] at hi

theorem read_dump_integ (u : State B) (j : Fin 2) :
    (read (dump u true)).integ j = u.integ j := by
  fin_cases j <;> rfl

theorem read_dump_full (u : State B) : read (dump u true) = u := by
  have hq := funext (fun i => read_dump_q u (full := true) i (.inl rfl))
  have hd := funext (fun i => read_dump_d u (full := true) i (.inl rfl))
  have hj := funext (read_dump_integ u)
  exact congrArg₂ (fun q d => State.mk q d (read (dump u true)).integ) hq hd |>.trans
    (congrArg (State.mk u.q u.d) hj)

variable {input output : State B} {dt : B} {full : Bool} {n : ℕ} {a : State ℝ}

theorem mem_of_dump_eq (h : dump input full = dump output full) (hm : input.Mem a full) :
    output.Mem a full := by
  constructor
  · intro i hi
    rw [← read_dump_q output i hi, ← h, read_dump_q input i hi]
    exact hm.q i hi
  · intro i hi
    rw [← read_dump_d output i hi, ← h, read_dump_d input i hi]
    exact hm.d i hi
  · intro hf j
    subst full
    rw [← read_dump_integ output j, ← h, read_dump_integ input j]
    exact hm.integ rfl j

noncomputable section

/-- Only the expression used for reducing the state changes. The exact
Taylor step, its outward rounding and its adaptive error are unchanged. -/
def run (input : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  (fun v => KernelTaylor.advance v dt full)^[n] input

theorem run_eq_steps (input : State B) (dt : B) (full : Bool) (n : ℕ) :
    run input dt full n = steps input dt full n := by
  unfold run Taylor.steps Scheme.steps
  rw [show (fun v => KernelTaylor.advance v dt full) = (fun v => reference.advance v dt full)
    from funext fun v => KernelTaylor.advance_eq v dt full]

/-- Compare every active midpoint and radius after exactly `n` updates. -/
def validBlock (input output : State B) (dt : B) (full : Bool) (n : ℕ) : Bool :=
  decide (dump (run input dt full n) full = dump output full)

def validStep (input output : State B) (dt : B) (full : Bool) : Bool :=
  validBlock input output dt full 1

theorem validBlock_iff :
    validBlock input output dt full n = true ↔
      dump (steps input dt full n) full = dump output full := by
  rw [validBlock, decide_eq_true_eq, run_eq_steps]

theorem validBlock_sound (h : validBlock input output dt full n = true) :
    dump (steps input dt full n) full = dump output full :=
  validBlock_iff.mp h

theorem validStep_sound (h : validStep input output dt full = true) :
    dump (advance input dt full) full = dump output full :=
  validBlock_sound (n := 1) h

theorem validBlock_full (h : validBlock input output dt true n = true) :
    steps input dt true n = output := by
  simpa only [read_dump_full] using congrArg read (validBlock_sound h)

/-- For point flights transfer only the four active entries. In full mode
the two integral enclosures carry over with no reset or enlargement. -/
theorem mem_block (h : validBlock input output dt full n = true)
    (hm : (steps input dt full n).Mem a full) : output.Mem a full :=
  mem_of_dump_eq (validBlock_sound h) hm

theorem mem_step (h : validStep input output dt full = true)
    (hm : (advance input dt full).Mem a full) : output.Mem a full :=
  mem_of_dump_eq (validStep_sound h) hm

end

end Kirchhoff.Certificate.Blocks
