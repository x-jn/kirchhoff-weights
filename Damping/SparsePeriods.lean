module

public import Weights.FactorsChain
public import Kirchhoff.Cascade.FarDomain
public import Unified.RestoreClock

@[expose] public section

/-!
# Incident periods for the actual signed slots

Every external slot uses its parent edge, including the reading
after the central flight. Its mark is the physical return with
the same supported frequency pair and the same complete period
as the selected passive itinerary.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Coupled

variable {p M K : ℕ} [NeZero p] (c : Clock Bool p M)
    {a f g β E lo hi : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {z : Param p}

theorem incident_periods
    (hr : CutAssembly.ReturnsOn a f g β E V y T B)
    (hb : CutBox P V lo hi) (H : Chosen (piecesOf P) a f g lo hi K z) :
    let r := itinerary P (factors z)
    (∀ l : c.Slot, l.future = false →
      r.U (c.slotLabel l) (introEdge (c.slotLabel l)) =
        Directions.ofPairOp (periodTable β E a f g (factors z) y B false (c.m.kind l.edge) l.pair)) ∧
    (∀ l : c.Slot, l.future = true →
      r.U (c.slotLabel l) (removeEdge (c.slotLabel l)+1) =
        Directions.ofPairOp (periodTable β E a f g (factors z) y B true (c.m.kind l.edge) l.pair)) := by
  intro r
  have ha := zero_lt_one.trans H.grows
  have he := hb.edge ha H.box_mem
  have hU := (hb.physical H hr.pos hr.section_mem hr.returns).1
  have hp (m : ℕ) (d : Bool) (i : S (atIndex p c.tag m)) (hi : i ≠ I _) :
      r.U (kept p c.tag m d i) (m + d.toNat) =
        Directions.ofPairOp (periodTable β E a f g (factors z) y B d (atIndex p c.tag m) i) := by
    have q := physical_period_at (route := r) ha c.tag hU
      (fun j => hr.section_mem _ (atMark_mem he hb.maps j))
      (fun j => (hr.pos _ (atMark_mem he hb.maps j)).le)
      (fun k s => (hr.edge he hb.maps k s).2)
      (model m d) d (model_chart m d) i hi
    rw [model_chart] at q
    exact q
  constructor
  · intro l hl
    rw [(c.slotLabel_intro l hl).2,slotLabel,hl]
    exact hp l.edge.val false l.pair l.external
  intro l hl
  rw [(c.slotLabel_remove l hl).2,slotLabel,hl]
  exact hp l.edge.val true l.pair l.external

end Kirchhoff.Unified.Stage.Restore.Clock
