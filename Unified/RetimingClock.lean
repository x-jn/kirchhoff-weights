module

public import Unified.RestoreClock

@[expose] public section

/-!
# Retiming past the last switch

The infinite outgoing table can change at or after the last mark.  The
finite layout, the mark of the final node and its physical unit are
already determined by the preceding entries.  No positive lower bound
on the waits, or even a nonempty stage, is needed for these identities.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Damping.Waits

variable {σ : Type} {p M : ℕ}

/-- Only the outgoing counts strictly before the terminal mark are fixed. -/
structure Retiming (c c' : Clock σ p M) : Prop where
  tag : c.tag = c'.tag
  short : c.short = c'.short
  long : c.long = c'.long
  out : ∀ j < M, c.out j = c'.out j

namespace Retiming

variable {c c' c'' : Clock σ p M} (h : Retiming c c')

theorem refl (c : Clock σ p M) : Retiming c c := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

include h

theorem symm : Retiming c' c :=
  ⟨h.tag.symm, h.short.symm, h.long.symm, fun j hj => (h.out j hj).symm⟩

theorem trans (g : Retiming c' c'') : Retiming c c'' :=
  ⟨h.tag.trans g.tag, h.short.trans g.short, h.long.trans g.long,
    fun j hj => (h.out j hj).trans (g.out j hj)⟩

theorem center {j : ℕ} (hj : j ≤ M) : c'.center j = c.center j := by
  unfold Clock.center middle nodeStart
  rw [← h.short, ← h.long]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [edgeSteps, edgeSteps, h.out k ((Finset.mem_range.mp hk).trans_le hj)]

theorem N : c'.N = c.N := h.center le_rfl

theorem owner {s : ℕ} (hs : s < c.N) : c'.owner s = c.owner s := by
  have ha := c.owner_mem s
  have hk : c.owner s < M := c.strict.lt_iff_lt.mp (ha.1.trans_lt hs)
  apply c'.owner_eq
  · rw [h.center hk.le]
    exact ha.1
  · rw [h.center hk]
    exact ha.2

theorem mark {s : ℕ} (hs : s ≤ c.N) : c'.mark s = c.mark s := by
  rcases hs.eq_or_lt with he|hl
  · rw [he, ← h.N, c'.mark_center M, h.N, c.mark_center M]
  have hk : c.owner s < M := c.strict.lt_iff_lt.mp ((c.owner_mem s).1.trans_lt hl)
  rw [Clock.mark, Clock.mark, h.owner hl, h.center hk.le, h.out _ hk]

theorem generation {s : ℕ} (hs : s ≤ c.N) :
    nodeGen c'.short c'.long c'.out s = nodeGen c.short c.long c.out s := by
  rcases hs.eq_or_lt with he|hl
  · rw [he, ← h.N, nodeGen_middle _ _ _ M, h.N, nodeGen_middle _ _ _ M]
  have ha := c.owner_mem s
  have hb := c'.owner_mem s
  rw [nodeGen_of_edge _ _ _ hb.1 hb.2, nodeGen_of_edge _ _ _ ha.1 ha.2, h.owner hl]

omit h in
/-- All dependent indices on an old path are determined by this finite record. -/
structure Window (σ : Type) (p M : ℕ) where
  tag : ℕ → σ
  left : Fin M → ℕ
  right : Fin M → ℕ
  N : ℕ

omit h in
def window (c : Clock σ p M) : Window σ p M :=
  ⟨c.tag, fun e => c.out e.val, fun e => incoming c.short c.long (e.val+1), c.N⟩

theorem window_eq : window c' = window c := by
  unfold window
  rw [← h.tag, ← h.short, ← h.long, h.N,
    show (fun e : Fin M => c'.out e.val) = (fun e => c.out e.val) from
      funext fun e => (h.out _ e.isLt).symm]

variable [NeZero p]

omit h in
abbrev Window.layout (w : Window σ p M) : UniformInverse.Layout (K p σ) (Fin M) :=
  ⟨fun e => atIndex p w.tag e.val, w.left, w.right⟩

omit h in
abbrev Window.Slot (w : Window σ p M) := Passive.Slot w.layout I

omit h in
abbrev Window.Path (w : Window σ p M) :=
  Weights.Inverse.Path w.layout S (fun b : w.Slot => b.Local w.N) w.N

theorem m : c'.m = c.m := congrArg Window.layout h.window_eq

theorem path_eq : c'.Path = c.Path := congrArg Window.Path h.window_eq

def path (z : c.Path) : c'.Path := cast h.path_eq.symm z

theorem path_heq (z : c.Path) : HEq (h.path z) z := cast_heq _ _

theorem path_apply {α : Sort*} (f : ∀ w : Window σ p M, w.Path → α) (z : c.Path) :
    f (window c') (h.path z) = f (window c) z := by
  have hs : (⟨window c', h.path z⟩ : Σ w : Window σ p M, w.Path) = ⟨window c, z⟩ :=
    Sigma.ext h.window_eq (h.path_heq z)
  exact congrArg (fun q : Σ w : Window σ p M, w.Path => f q.1 q.2) hs

theorem path_apply_heq (Y : Window σ p M → Type)
    (f : ∀ w : Window σ p M, w.Path → Y w) (z : c.Path) :
    HEq (f (window c') (h.path z)) (f (window c) z) := by
  have hs := h.path_apply (fun w x => (⟨w, f w x⟩ : Σ w, Y w)) z
  exact (Sigma.mk.inj hs).2

end Retiming
end Kirchhoff.Unified.Stage.Restore.Clock
