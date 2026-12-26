module

public import Kirchhoff.Certificate.LongBlocks
public import Kirchhoff.Certificate.Timeline

@[expose] public section

/-!
# Eighty-step nominal flight

The alternate grid ends at the same nominal time as the reference grid.
Only the time and the real orbit are identified there. Integer endpoints
obtained with different subdivisions must be checked separately.
-/

namespace Kirchhoff.Certificate.LongTimeline

open Taylor

variable {i : Fin 91} {full : Bool} {j n m : ℕ} {a b : State B}

noncomputable def clock (i : Fin 91) (j : ℕ) : ℝ :=
  j * (Section.trial i / 80)

def AtStep (i : Fin 91) (full : Bool) (j : ℕ) (a : State B) : Prop :=
  ∀ ⦃y v : ℝ⦄ ⦃q : Fin 8 → ℝ → ℝ⦄, Section.InBox i full y v →
    Equations q full → state q 0 = Section.start i y v →
    a.Mem (state q (clock i j)) full

theorem zero (i : Fin 91) (full : Bool) :
    AtStep i full 0 (Section.initial i full) := by
  intro y v q hy _ hq
  rw [clock, Nat.cast_zero, zero_mul, hq]
  exact hy.initial_mem

/-- Transport the enclosure through `m` substeps of degree `n`. -/
theorem block (h : AtStep i full j a)
    (p : LongStep.validBlock KernelTaylor.polynomial a b (LongStep.dt80 i) full n m = true)
    (hn : 6 ≤ n := by decide) (hn' : n ≤ 42 := by decide) :
    AtStep i full (j + m) b := by
  intro y v q hy e hq
  have hE : EventBox.energy (state q 0) = 1001 / 2000 := by
    rw [hq]
    exact hy.start_energy
  have ht := LongStep.mem_stepsWith KernelTaylor.polynomial_eq_reference e hE
    (h hy e hq) (LongStep.mem_dt80 i) (LongStep.dt80_size i) hn hn' m
  rw [clock, Nat.cast_add, add_mul]
  exact LongStep.mem_block p ht

theorem clock_nominal (i : Fin 91) : clock i 80 = Timeline.clock i 256 := by
  unfold clock Timeline.clock
  push_cast
  ring

theorem at_nominal (h : AtStep i full 80 a) : Timeline.AtStep i full 256 a := by
  intro y v q hy e hq
  rw [← clock_nominal]
  exact h hy e hq

/-- Use the signed degree-42 correction at the common nominal time. -/
theorem correction (p : AtStep i full 80 a) (hw : EventBox.WindowValid a)
    (hc : Blocks.validStep a b (EventBox.correction a) full = true) :
    Timeline.AtReturn i full b :=
  Timeline.correction (at_nominal p) hw hc

end Kirchhoff.Certificate.LongTimeline
