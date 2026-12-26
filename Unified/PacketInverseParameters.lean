module

public import Unified.PacketInversePrefix
public import Unified.PacketSampleRetained

@[expose] public section

/-!
# Pullback of the evaluated reference on the old edges

The incoming and outgoing source parameters can differ at a switch.
The equality below therefore compares tagged readings, including both
endpoints of every retained edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.EdgeTypes MeasureTheory
open Cascade.Directions (Pair)
open Weights.Inverse (Times)
open Weights.Cluster (Param Band Packets)
open Bootstrap (evaluate Parameters Reference)

variable {σ : Type} {p M : ℕ}

private theorem eval_of_layout {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    (φ : ∀ k : K p σ, ℤ → Pair → S k → Pair)
    {q : Parameters L Pair} {q' : Parameters L' Pair}
    (hl : L' = L)
    (hq : ∀ e (i : Times L' e) (u : Times L e), i.val = u.val → q' e i = q e u) :
    HEq (evaluate (S := S) (fun e i => φ (L'.kind e) i.val) q')
      (evaluate (S := S) (fun e i => φ (L.kind e) i.val) q) := by
  subst L'
  have heq : q' = q := funext fun e => funext fun i => hq e i i rfl
  rw [heq]

variable [NeZero p] {c₀ : Clock σ p M} {c : Clock σ p (M+1)}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c₀.PacketSystem D r ν} {z : c₀.Path} {κ : ℕ → Packets D r → ℝ}
    {model : Parameters c.m Pair}

theorem retained_evaluate
    (h : Retiming c₀ c.previous) (φ : ∀ k : K p σ, ℤ → Pair → S k → Pair)
    (hm : ∀ e : Fin M, ∀ i : c.Time e.castSucc,
      model e.castSucc i = g.edgeReading z κ e.val (c.stamp e.castSucc i)) :
    (fun e : Fin M =>
      evaluate (S := S) (fun e i => φ (c.m.kind e) i.val) model e.castSucc) =
    h.reindexState
      (evaluate (S := S) (fun e i => φ (c₀.m.kind e) i.val) (g.sourceParams z κ)) := by
  have hc : RetainedClock c₀ c := ⟨Nat.le_succ M,h.short,h.long,h.out⟩
  let q' : Parameters c.previous.m Pair := fun e => model e.castSucc
  apply eq_of_heq
  refine (eval_of_layout (q' := q') (q := g.sourceParams z κ) φ h.m ?_).trans
    (h.reindexState_heq _).symm
  intro e i u hi
  have ht : hc.oldTime e.castSucc e.isLt i = u := Subtype.ext hi
  exact (hm e i).trans ((hc.old_reading g z κ e.castSucc e.isLt i).trans
    (congrArg (g.sourceParams z κ e) ht))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
