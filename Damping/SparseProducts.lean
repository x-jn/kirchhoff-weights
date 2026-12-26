module

public import Unified.RestoreClock
public import Unified.InverseRetained

@[expose] public section

/-!
# The products used in the signed matching system

The two external directions use the inverse future transfer and the
forward past transfer. The internal ends remain fixed throughout.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block along)
open Kirchhoff.Weights.Inverse Kirchhoff.Weights.Phase
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    (e : ℕ → ℕ) (K : ℕ) (T : Label → ℕ → Op)
    {P Q : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}

/-- The order of the two entries agrees with `Slot.product`. -/
def bandProducts : Bands c.m S := fun m j =>
  if j = I (c.m.kind m) then (1,1) else
    (futureProduct c.short c.long e K M T (kept p c.tag m.val true j),
      pastProduct c.short c.long e K T (kept p c.tag m.val false j))

theorem bandProducts_fixed : FixedEnds c.m I (c.bandProducts e K T) := by
  constructor <;> intro m _ <;> simp [bandProducts]

theorem bandProducts_past (b : c.Slot) (hb : b.future = false) :
    b.product (c.bandProducts e K T) =
      pastProduct c.short c.long e K T (c.slotLabel b) := by
  rw [Passive.Slot.product,ite_eq_right (by simp [hb]),bandProducts,ite_eq_right b.external,
    slotLabel,hb]

theorem bandProducts_future (b : c.Slot) (hb : b.future = true) :
    b.product (c.bandProducts e K T) =
      futureProduct c.short c.long e K M T (c.slotLabel b) := by
  rw [Passive.Slot.product,ite_eq_left hb,bandProducts,ite_eq_right b.external,slotLabel,hb]

theorem slot_past_endpoint (b : c.Slot) (hb : b.future = false)
    (hl : ∀ k j, Block (P k j))
    (heq : r.U (c.slotLabel b) (introEdge (c.slotLabel b)) =
      ofPairOp (P (c.m.kind b.edge) b.pair)) :
    ‖b.vector P Q‖ = 1 ∧
      HalfStay.Endpoint (r.U (c.slotLabel b) (introEdge (c.slotLabel b))) .past (b.vector P Q) := by
  rw [heq,Passive.Slot.vector,ite_eq_right (by simp [hb])]
  exact ⟨((hl _ _).endpoint .past).1,((hl _ _).endpoint .past).2.2⟩

theorem slot_future_endpoint (b : c.Slot) (hb : b.future = true)
    (hr : ∀ k j, Block (Q k j))
    (heq : r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) =
      ofPairOp (Q (c.m.kind b.edge) b.pair)) :
    ‖b.vector P Q‖ = 1 ∧
      HalfStay.Endpoint (r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1))
        .future (b.vector P Q) := by
  rw [heq,Passive.Slot.vector,ite_eq_left hb]
  exact ⟨((hr _ _).endpoint .future).1,((hr _ _).endpoint .future).2.2⟩

theorem continuous_bandProducts {X : Type*} [TopologicalSpace X]
    {U : X → Label → ℕ → Op} (hu : ∀ i j, Continuous fun x => U x i j) :
    Continuous (fun x => c.bandProducts e K (U x)) := by
  apply continuous_pi
  intro m
  apply continuous_pi
  intro j
  by_cases hj : j = I _
  · simp only [bandProducts,ite_eq_left hj]
    exact continuous_const
  simp only [bandProducts,ite_eq_right hj]
  exact (continuous_adjugate.comp
    (Kirchhoff.Cascade.Products.continuous_segment
      (A := fun x => U x (kept p c.tag m.val true j)) (hu _) _ _)).prodMk
    (Kirchhoff.Cascade.Products.continuous_segment
      (A := fun x => U x (kept p c.tag m.val false j)) (hu _) _ _)

end Kirchhoff.Unified.Stage.Restore.Clock
