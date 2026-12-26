module

public import Kirchhoff.Certificate.Blocks
public import Kirchhoff.Certificate.Nodes

@[expose] public section

/-!
# Composing certified enclosures along a flight

The time index counts nominal steps from the section. Each link uses all
active entries of the preceding checkpoint. The event correction is a
separate signed step applied after 256 nominal steps.
-/

namespace Kirchhoff.Certificate.Timeline

open Taylor

variable {i : Fin 91} {full : Bool} {j n : ℕ} {a b : State B}

noncomputable def clock (i : Fin 91) (j : ℕ) : ℝ :=
  j * (Section.trial i / 256)

def AtStep (i : Fin 91) (full : Bool) (j : ℕ) (a : State B) : Prop :=
  ∀ {y v : ℝ} {q : Fin 8 → ℝ → ℝ}, Section.InBox i full y v →
    Equations q full → state q 0 = Section.start i y v →
    a.Mem (state q (clock i j)) full

theorem zero (i : Fin 91) (full : Bool) :
    AtStep i full 0 (Section.initial i full) := by
  intro y v q hy _ h
  rw [clock, Nat.cast_zero, zero_mul, h]
  exact hy.initial_mem

theorem block (h : AtStep i full j a)
    (p : Blocks.validBlock a b (Section.dt i) full n = true) :
    AtStep i full (j + n) b := by
  intro y v q hy e hq
  have hE : EventBox.energy (state q 0) = 1001 / 2000 := by
    rw [hq]
    exact hy.start_energy
  have ht := mem_steps e hE (h hy e hq) (Section.mem_dt i) (Section.dt_size i) n
  rw [clock, Nat.cast_add, add_mul]
  exact Blocks.mem_block p ht

/-- The corrected enclosures always concern the first positive zero. -/
def AtReturn (i : Fin 91) (full : Bool) (b : State B) : Prop :=
  ∀ {y v : ℝ} {q : Fin 8 → ℝ → ℝ}, Section.InBox i full y v →
    Equations q full → state q 0 = Section.start i y v →
    ∃ T, EventBox.IsReturn (state q) T ∧ b.Mem (state q T) full

theorem correction (p : AtStep i full 256 a) (hw : EventBox.WindowValid a)
    (hc : Blocks.validStep a b (EventBox.correction a) full = true) :
    AtReturn i full b := by
  intro y v q hy e hq
  have hE : EventBox.energy (state q 0) = 1001 / 2000 := by
    rw [hq]
    exact hy.start_energy
  have hx : 0 < (state q 0).q 0 := by rw [hq]; exact hy.start_x_pos
  have hp : (state q 0).d 0 = 0 := by rw [hq]; rfl
  have ho := e.baseOrbit hE hx hp
  have ha := p hy e hq
  rw [show clock i 256 = Section.trial i by unfold clock; push_cast; ring] at ha
  obtain ⟨T, _, hR, hd⟩ := EventBox.locate ho (Section.trial_bounds i) ha hw
  refine ⟨T, hR, Blocks.mem_step hc ?_⟩
  have hm := mem_advance e hE ha hd hw.2.2.2
  rwa [add_sub_cancel] at hm

/-- All ten intervals for a given row bound the corresponding real observations.
The centre and a point of the rectangle need not have the same return time. -/
def Encloses (i : Fin 91) : Prop :=
  ∀ {q₀ q : Fin 8 → ℝ → ℝ} {y v : ℝ}, Section.InBox i true y v →
    Equations q₀ false →
    state q₀ 0 = Section.start i (Section.center i).1 (Section.center i).2 →
    Equations q true → state q 0 = Section.start i y v →
    ∃ t₀ t, EventBox.IsReturn (state q₀) t₀ ∧ EventBox.IsReturn (state q) t ∧
      EventBox.OutputMem (Table.output i) (state q 0) (state q₀ t₀) (state q t)

theorem finish (h₀ : AtReturn i false a) (h : AtReturn i true b)
    (hv : EventBox.OutputValid (Section.initial i true) a b)
    (he : EventBox.output (Section.initial i true) a b = Table.output i) :
    Encloses i := by
  intro q₀ q y v hy e₀ hq₀ e hq
  obtain ⟨t₀, ht₀, ha⟩ := h₀ (Section.center_inBox i false) e₀ hq₀
  obtain ⟨t, ht, hb⟩ := h hy e hq
  refine ⟨t₀, t, ht₀, ht, ?_⟩
  rw [← he, hq]
  exact EventBox.output_mem hy.initial_mem ha hb hv

end Kirchhoff.Certificate.Timeline
