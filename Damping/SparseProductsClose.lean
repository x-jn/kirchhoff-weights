module

public import Damping.SparseProducts

@[expose] public section

/-!
# Determinants and orientation of the matching products

At the internal index both transfers are the identity. At an
external index each of the two distinct labels is read in its own
direction and at its own incident mark.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block along)
open Kirchhoff.Cascade.PassiveRoute Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Inverse Kirchhoff.Weights.Phase
open scoped Classical

variable {σ : Type} {p M K : ℕ} [NeZero p] (c : Clock σ p M)
    {e : ℕ → ℕ} {T : Label → ℕ → Op} {B d θ μ : ℝ}
    {P Q : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}

theorem bandProducts_close (hr : Prepared r K) (hK : 2 ≤ K) (hθ : 0 ≤ θ)
    (ht : PreparedBands r c.short c.long e K M T B d θ μ)
    (hdet : ∀ i ∈ support M, ∀ s, (T i s).det = 1)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ b : c.Slot, b.future = false →
      r.U (c.slotLabel b) (introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) = ofPairOp (Q (c.m.kind b.edge) b.pair)) :
    BandsClose c.m P Q (c.bandProducts e K T) θ := by
  intro m j
  by_cases hj : j = I _
  · have hd : (1 : Op).det = 1 := by
      change LinearMap.det ((1 : Op).toLinearMap) = 1
      rw [ContinuousLinearMap.toLinearMap_one,map_one]
    simp only [bandProducts,ite_eq_left hj,hd,
      (empty_band ((hl (c.m.kind m) j).endpoint .past).1).2.1,
      (empty_band ((hq (c.m.kind m) j).endpoint .future).1).2.1,
      sub_self,norm_zero,hθ,and_self]
  let f : c.Slot := ⟨m,j,hj,true⟩
  let b : c.Slot := ⟨m,j,hj,false⟩
  have hs : removeEdge (c.slotLabel f) + 1 ≤ M := by
    rw [(c.slotLabel_remove f rfl).2]
    exact m.isLt
  have hu := (mem_support.mp (c.slotLabel_mem b)).le
  rw [bandProducts,ite_eq_right hj]
  refine ⟨?_,?_,ht.removal hr hs (hq _ _) (hf f rfl),ht.introduction hr hK hu (hl _ _) (hp b rfl)⟩
  · exact (det_adjugate _).trans (segment_det_one (hdet _ (c.slotLabel_mem f)) _ _)
  exact segment_det_one (hdet _ (c.slotLabel_mem b)) _ _

end Kirchhoff.Unified.Stage.Restore.Clock
