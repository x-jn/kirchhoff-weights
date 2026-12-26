module

public import Kirchhoff.Slow.Section

@[expose] public section

/-!
# Sign restoration at the end of one lifted arc

A low mode is negated at every hit. The high mode retains its sign only
at the exit of B. The same sign is applied to both copies of a duplicated
mode. The real slow coordinates are unchanged.
-/

noncomputable section
namespace Kirchhoff.Slow.Flight

open Certificate.Event
open Section (Side lowPair highPair)
open Rotation (State physicalEnergy lift)

def restore : Side → Fin 91 → State → State
  | .low, i, w => ((-w.1.1, w.1.2), highSign i.val • w.2)
  | .high, i, w => ((highSign i.val • w.1.1, w.1.2), -w.2)

def reflect : Side → Fin 91 → State → State
  | .low, i, w => (-w.1, highSign i.val • w.2)
  | .high, i, w => (highSign i.val • w.1, -w.2)

@[simp] theorem lowPair_restore (s : Side) (i : Fin 91) (w : State) :
    lowPair s (restore s i w) = -lowPair s w := by cases s <;> rfl

@[simp] theorem highPair_restore (s : Side) (i : Fin 91) (w : State) :
    highPair s (restore s i w) = highSign i.val • highPair s w := by cases s <;> rfl

@[simp] theorem slow_restore (s : Side) (i : Fin 91) (w : State) :
    (restore s i w).1.2 = w.1.2 := by cases s <;> rfl

theorem lift_restore (s : Side) (i : Fin 91) (ε : ℝ) (w : State) :
    lift ε (restore s i w) = reflect s i (lift ε w) := by
  rcases w with ⟨⟨q, θ, ℓ⟩, y⟩
  cases s <;> simp only [restore, reflect, lift, highSign] <;>
    split <;> simp [Coordinates.chart_neg]

theorem energy_reflect (s : Side) (i : Fin 91) (β : ℝ) (w : State) :
    physicalEnergy β (reflect s i w) = physicalEnergy β w := by
  cases s <;> simp only [reflect, highSign] <;> split <;> simp [physicalEnergy]

theorem energy_restore (s : Side) (i : Fin 91) (β ε : ℝ) (w : State) :
    physicalEnergy β (lift ε (restore s i w)) = physicalEnergy β (lift ε w) := by
  rw [lift_restore, energy_reflect]


theorem state_of_hit (s : Side) (w : State) (hw : (lowPair s w).2 = 0) :
    Section.state s (highPair s w, w.1.2) (lowPair s w).1 = w := by
  rcases w with ⟨⟨⟨x, v⟩, η⟩, y, u⟩
  cases s <;> simp [lowPair, highPair, Section.state] at hw ⊢ <;> exact hw.symm

/-- On the regular root branch, the restored terminal state is precisely
the point computed by the next section chart. -/
theorem restore_eq_embed (s : Side) (i : Fin 91) {β E ε : ℝ} {w : State}
    (hβ : 0 < β) (hw : (lowPair s w).2 = 0)
    (hr : Section.regular β (ε, highSign i.val • highPair s w, w.1.2) (-(lowPair s w).1))
    (he : physicalEnergy β (lift ε w) = E) :
    restore s i w = Section.embed s β E (ε, highSign i.val • highPair s w, w.1.2) := by
  have hw' : (lowPair s (restore s i w)).2 = 0 := by simp [hw]
  have hs := state_of_hit s _ hw'
  rw [highPair_restore, slow_restore, lowPair_restore, Prod.fst_neg] at hs
  have he' : Section.energy s β (ε, highSign i.val • highPair s w, w.1.2) (-(lowPair s w).1) = E := by
    unfold Section.energy
    dsimp
    rw [hs, energy_restore, he]
  rw [Section.embed, Section.root_eq hβ hr he']
  exact hs.symm

end Kirchhoff.Slow.Flight
