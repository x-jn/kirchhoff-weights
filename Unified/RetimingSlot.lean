module

public import Unified.RetimingClock

@[expose] public section

/-!
# Reindexing passive slots and their endpoint data
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Op ofPairOp)
open Cascade.Trial.Active (Periods)

variable {σ : Type} {p M : ℕ} [NeZero p] {c c' : Clock σ p M} (h : Retiming c c')

include h

def slot (b : c.Slot) : c'.Slot := cast (congrArg Window.Slot h.window_eq.symm) b

theorem slot_heq (b : c.Slot) : HEq (h.slot b) b := cast_heq _ _

theorem slot_apply {α : Sort*} (f : ∀ w : Window σ p M, w.Slot → α) (b : c.Slot) :
    f (window c') (h.slot b) = f (window c) b := by
  have hs : (⟨window c', h.slot b⟩ : Σ w : Window σ p M, w.Slot) = ⟨window c, b⟩ :=
    Sigma.ext h.window_eq (h.slot_heq b)
  exact congrArg (fun q : Σ w : Window σ p M, w.Slot => f q.1 q.2) hs

theorem slot_surjective : Function.Surjective h.slot := by
  intro b
  exact ⟨h.symm.slot b, eq_of_heq ((h.slot_heq _).trans (h.symm.slot_heq b))⟩

theorem slot_edge (b : c.Slot) : (h.slot b).edge = b.edge :=
  h.slot_apply (fun _ b => b.edge) b

theorem slot_future (b : c.Slot) : (h.slot b).future = b.future :=
  h.slot_apply (fun _ b => b.future) b

theorem slot_inner (b : c.Slot) : (h.slot b).inner = b.inner :=
  h.slot_apply (fun _ b => b.inner) b

theorem slotLabel (b : c.Slot) : c'.slotLabel (h.slot b) = c.slotLabel b :=
  h.slot_apply (fun w b => kept p w.tag b.edge.val b.future b.pair) b

theorem periods (f : Label → Op) (P : Periods (S (p := p) (σ := σ))) {d : Bool}
    (hp : ∀ b : c.Slot, b.future = d →
      f (c.slotLabel b) = ofPairOp (P (c.m.kind b.edge) b.pair)) :
    ∀ b : c'.Slot, b.future = d →
      f (c'.slotLabel b) = ofPairOp (P (c'.m.kind b.edge) b.pair) := by
  have e := congrArg (fun w : Window σ p M => ∀ b : w.Slot, b.future = d →
    f (kept p w.tag b.edge.val b.future b.pair) = ofPairOp (P (w.layout.kind b.edge) b.pair))
    h.window_eq
  exact e.mpr hp

def localTime (b : c.Slot) (u : b.Local c.N) : (h.slot b).Local c'.N :=
  cast (h.slot_apply (fun w b => b.Local w.N) b).symm u

theorem localTime_heq (b : c.Slot) (u : b.Local c.N) : HEq (h.localTime b u) u :=
  cast_heq _ _

private theorem local_data (b : c.Slot) (u : b.Local c.N) (z : c.Path) :
    (⟨window c', h.path z, h.slot b, h.localTime b u⟩ :
      Σ w : Window σ p M, w.Path × (Σ b : w.Slot, b.Local w.N)) =
      ⟨window c,z,b,u⟩ := by
  have e {w w' : Window σ p M} {x : w.Path} {x' : w'.Path}
      {d : w.Slot} {d' : w'.Slot} {i : d.Local w.N} {i' : d'.Local w'.N}
      (hw : w' = w) (hx : HEq x' x) (hd : HEq d' d) (hi : HEq i' i) :
      (⟨w',x',d',i'⟩ : Σ q : Window σ p M, q.Path × (Σ j : q.Slot, j.Local q.N)) =
        ⟨w,x,d,i⟩ := by
    subst w'
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hd
    obtain rfl := eq_of_heq hi
    rfl
  exact e h.window_eq (h.path_heq z) (h.slot_heq b) (h.localTime_heq b u)

theorem local_index (b : c.Slot) (u : b.Local c.N) :
    (h.slot b).index (h.localTime b u) = b.index u :=
  congrArg (fun q : Σ w : Window σ p M, w.Path × (Σ j : w.Slot, j.Local w.N) =>
    q.2.2.1.index q.2.2.2) (h.local_data b u 0)

theorem passive_at (z : c.Path) (b : c.Slot) (u : b.Local c.N) :
    (h.path z).2.1 (h.slot b) (h.localTime b u) = z.2.1 b u :=
  congrArg (fun q : Σ w : Window σ p M, w.Path × (Σ j : w.Slot, j.Local w.N) =>
    q.2.1.2.1 q.2.2.1 q.2.2.2) (h.local_data b u z)

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
