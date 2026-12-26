module

public import Unified.RetimingClock
public import Unified.RestorePast

@[expose] public section

/-!
# Invariance of the physical reading

The reader chooses an arbitrary occurrence of a label at a given date.
We transport the relation of occurring with a specified value and use
matching on each side.  No compatibility of two classical choices is
assumed.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair)
open Weights.Inverse (Times node Joined)

variable {σ : Type} {p M : ℕ} [NeZero p] {c c' : Clock σ p M}
    (h : Retiming c c') {α μ β : ℝ} {z : c.Path} {s : ℕ}

include h

theorem preserves_matches (hz : c.Matches z) : c'.Matches (h.path z) := by
  have e := h.path_apply (fun w x => Joined w.layout I x.1 ∧
    ∀ b : w.Slot, b.active x.1 = x.2.1 b (b.bound w.N)) z
  exact e.mpr hz

theorem small (hz : c.Small α z) : c'.Small α (h.path z) := by
  have e := h.path_apply (fun w x => ∀ b : w.Slot, ∀ u : b.Local w.N,
    ‖x.2.1 b u‖ ≤ Damping.Waits.cutoff α c.short
      (kept p w.tag b.edge.val b.future b.pair).1) z
  unfold Clock.Small
  rw [← h.short]
  exact e.mpr hz

theorem prepared (hz : c.Prepared μ z) : c'.Prepared μ (h.path z) := by
  have e := h.path_apply (fun w x => ∀ b : w.Slot, b.future = false →
    kept p w.tag b.edge.val b.future b.pair ≠ (1,Letter.F) →
    ∀ u : b.Local w.N, b.index u = 0 →
      ‖x.2.1 b u‖ ≤ 2 * Real.exp (-μ * c.long
        ((kept p w.tag b.edge.val b.future b.pair).1-1))) z
  unfold Clock.Prepared
  rw [← h.long]
  exact e.mpr hz

theorem first (z : c.Path) : (h.path z).2.2 0 = z.2.2 0 :=
  h.path_apply (fun _ x => x.2.2 0) z

theorem energyAt (z : c.Path) (s : ℕ) : c'.energyAt (h.path z) s = c.energyAt z s :=
  h.path_apply (fun w x => x.2.2 ⟨min s w.N, by omega⟩) z

theorem active (z : c.Path) : HEq (h.path z).1 z.1 :=
  h.path_apply_heq (fun w => w.layout.States S) (fun _ x => x.1) z

theorem left (e : Fin M) : c'.m.left e = c.m.left e := (h.out _ e.isLt).symm

theorem right (e : Fin M) : c'.m.right e = c.m.right e :=
  congrArg (fun L => L.right e) h.m

/-- Return indices retain their integer coordinates exactly. -/
def time (e : Fin M) (i : c.Time e) : c'.Time e :=
  ⟨i.val, by rw [h.left, h.right]; exact i.property⟩

theorem time_val (e : Fin M) (i : c.Time e) : (h.time e i).val = i.val := rfl

theorem time_surjective (e : Fin M) : Function.Surjective (h.time e) :=
  fun i => ⟨h.symm.time e i, Subtype.ext rfl⟩

theorem stamp (e : Fin M) (i : c.Time e) : c'.stamp e (h.time e i) = c.stamp e i := by
  rw [c'.stamp_eq, c.stamp_eq, h.center e.isLt.le, h.time_val, h.left]

theorem active_at (z : c.Path) (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    (h.path z).1 e (h.time e i) j = z.1 e i j := by
  have t := h.path_apply (fun w x => ∀ k : Times w.layout e, k.val = i.val →
    x.1 e k j = z.1 e i j) z
  exact t.mpr (fun k hk => by obtain rfl := Subtype.ext hk; rfl) (h.time e i) rfl

omit h in
private def records (w : Window σ p M) (x : w.Path) (s : ℕ) (l : Label) (v : Pair) : Prop :=
  (∃ (e : Fin M) (i : Times w.layout e) (j : S (w.layout.kind e)),
    node w.layout e i.val = s ∧ kept p w.tag e.val (side i.val) j = l ∧ x.1 e i j = v) ∨
  (∃ (b : w.Slot) (u : b.Local w.N), b.index u = s ∧
    kept p w.tag b.edge.val b.future b.pair = l ∧ x.2.1 b u = v)

omit h in
private theorem records_iff {v : Pair} {l : Label} :
    records (window c) z s l v ↔
      ∃ a : c.Entry, a.date = s ∧ a.key = l ∧ a.get z = v := by
  constructor
  · rintro (⟨e,i,j,hs,hl,hv⟩|⟨b,u,hs,hl,hv⟩)
    · exact ⟨.active e i j,hs,hl,hv⟩
    · exact ⟨.passive b u,hs,hl,hv⟩
  · rintro ⟨a,hs,hl,hv⟩
    cases a with
    | active e i j => exact Or.inl ⟨e,i,j,hs,hl,hv⟩
    | passive b u => exact Or.inr ⟨b,u,hs,hl,hv⟩

private theorem entries {v : Pair} {l : Label} (z : c.Path) :
    (∃ a : c'.Entry, a.date = s ∧ a.key = l ∧ a.get (h.path z) = v) ↔
      ∃ a : c.Entry, a.date = s ∧ a.key = l ∧ a.get z = v := by
  rw [← records_iff, ← records_iff, h.path_apply (fun w x => records w x s l v) z]

theorem read (hz : c.Matches z) (s : ℕ) (l : Label) :
    c'.read s l (h.path z) = c.read s l z := by
  classical
  by_cases he : ∃ a : c.Entry, a.date = s ∧ a.key = l
  · obtain ⟨a,rfl,rfl⟩ := he
    obtain ⟨a',hs,hl,ha⟩ := (h.entries (s := a.date) (l := a.key) (v := a.get z) z).mpr
      ⟨a,rfl,rfl,rfl⟩
    rw [c.read_eq hz a, ← hs, ← hl, c'.read_eq (h.preserves_matches hz) a', ha]
  have he' : ¬ ∃ a : c'.Entry, a.date = s ∧ a.key = l := by
    rintro ⟨a,hs,hl⟩
    obtain ⟨b,hb,hk,_⟩ := (h.entries (s := s) (l := l) (v := a.get (h.path z)) z).mp
      ⟨a,hs,hl,rfl⟩
    exact he ⟨b,hb,hk⟩
  rw [Clock.read, Clock.read, dite_eq_right he', dite_eq_right he]
  rfl

theorem chart (hz : c.Matches z) (s : ℕ) : c'.chart (h.path z) s = c.chart z s :=
  funext (h.read hz s)

omit [NeZero p] in
theorem omitted (hs : s ≤ c.N) : c'.omitted s = c.omitted s := congrArg low (h.mark hs)

theorem margin (hz : c.Matches z) (hs : s ≤ c.N) :
    c'.margin β (h.path z) s = c.margin β z s := by
  rw [Clock.margin, Clock.margin, h.omitted hs, h.energyAt, h.chart hz]

theorem state (hz : c.Matches z) (ε : ℕ → ℝ) (hs : s ≤ c.N) :
    c'.state β ε (h.path z) s = c.state β ε z s := by
  rw [Clock.state, Clock.state, h.omitted hs, h.energyAt, h.chart hz]

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
