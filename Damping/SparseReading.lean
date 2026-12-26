module

public import Damping.SparseProducts
public import Unified.StagePrepared

@[expose] public section

/-!
# Reading both products at the signed chart

The transfer and the endpoint in a passive comparison are taken
from the same physical slot as in the coupled system.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Inverse Weights.Phase

variable {σ : Type} {p M K : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {e : ℕ → ℕ} {T : Label → ℕ → Op}
    {P Q : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}

theorem reading_of_products
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hp : ∀ b : c.Slot, b.future = false →
      r.U (c.slotLabel b) (introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) = ofPairOp (Q (c.m.kind b.edge) b.pair))
    (b : c.Slot) :
    c.Reading e K T r b (b.product (c.bandProducts e K T)) (b.vector P Q) := by
  have h₀ (hb : b.future = false) :=
    c.slot_past_endpoint (Q := Q) (r := r) b hb hl (hp b hb)
  have h₁ (hb : b.future = true) :=
    c.slot_future_endpoint (P := P) (r := r) b hb hr (hf b hb)
  refine ⟨?_,fun hb => ⟨(h₀ hb).2,c.bandProducts_past e K T b hb⟩,
    fun hb => ⟨(h₁ hb).2,c.bandProducts_future e K T b hb⟩⟩
  cases hb : b.future with
  | false => exact (h₀ hb).1
  | true => exact (h₁ hb).1

end Kirchhoff.Unified.Stage.Restore.Clock
