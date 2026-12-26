module

public import Kirchhoff.Cascade.FarFamily
public import Weights.FactorsChain
public import Unified.RestoreClock

@[expose] public section

/-!
# Reading the complete-generation geometry at any truncated clock

The zero-wait model of a single edge has its two endpoints at indices
zero and one. Thus the geometric identities on complete generations
give the incident periods even on a clock stopped halfway through
its final generation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods Geometry)
open Weights.Coupled

variable {σ : Type} {p M : ℕ} [NeZero p]

theorem periods_of_geometry (c : Clock σ p M)
    {L R : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}
    (hg : ∀ N w, Geometry (kind := kind (N := N) p c.tag) I (kind_card p c.tag) L R r w) :
    (∀ l : c.Slot, l.future = false →
      r.U (c.slotLabel l) (introEdge (c.slotLabel l)) =
        Directions.ofPairOp (L (c.m.kind l.edge) l.pair)) ∧
    (∀ l : c.Slot, l.future = true →
      r.U (c.slotLabel l) (removeEdge (c.slotLabel l)+1) =
        Directions.ofPairOp (R (c.m.kind l.edge) l.pair)) := by
  constructor
  · intro l hl
    rw [(c.slotLabel_intro l hl).2,slotLabel,hl]
    let m := l.edge.val
    have h := (hg (m+1) (fun _ => 0)).leftPeriod (model m false).1 l.pair l.external
    exact h
  intro l hl
  rw [(c.slotLabel_remove l hl).2,slotLabel,hl]
  let m := l.edge.val
  have h := (hg (m+1) (fun _ => 0)).rightPeriod (model m true).1 l.pair l.external
  exact h

variable {a f g β E d D μ : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {hf : ∀ j, (P j).b.frame = CutFrame.frame j} {b : Values p}

theorem selected_periods (c : Clock Bool p M)
    (htag : c.tag = tags (signs P))
    (h : CutAssembly.selectedFamily P B d D μ b hf) :
    let r := itinerary P b
    (∀ l : c.Slot, l.future = false →
      r.U (c.slotLabel l) (introEdge (c.slotLabel l)) =
        Directions.ofPairOp (periodTable β E a f g b y B false (c.m.kind l.edge) l.pair)) ∧
    (∀ l : c.Slot, l.future = true →
      r.U (c.slotLabel l) (removeEdge (c.slotLabel l)+1) =
        Directions.ofPairOp (periodTable β E a f g b y B true (c.m.kind l.edge) l.pair)) := by
  apply c.periods_of_geometry
  rw [htag]
  exact h.geometry

end Kirchhoff.Unified.Stage.Restore.Clock
