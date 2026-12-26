module

public import Damping.SparseSlots
public import Unified.RestoreClock
public import Unified.RestoreSection

@[expose] public section

/-!
# Reading the incoming pair on the signed clock

Every positive-generation label is represented by an incoming slot.
The energy root affects only the omitted coordinate, which is never the
one read on a passive slot. Thus the arc data and the finite solution
agree on every node needed in the exponential estimate.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Kirchhoff.Unified.Stage.Restore
open Set Real

variable {σ : Type} {p M : ℕ} [NeZero p] (cl : Clock σ p M)
    {b : cl.Box} {left right : Periods (S (p := p) (σ := σ))}
    {T : b.box → Bands cl.m S} {X Y : b.box → cl.State}
    {F : b.box → cl.Slot → ℕ → Op} {damp : b.box → cl.Slot → ℕ → ℝ}
    {loss : b.box → ℕ → ℝ} {t : b.box}
    {β R a A B c d μ : ℝ} {W : ℕ}
    {ω δ g : Label → ℝ} {C : Join.Chain β ω δ cl.N} {sign en : ℕ → ℝ}

theorem chainIncoming_of_clock
    (h : b.Solves left right X Y T F damp loss t)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (hsupp : C.I ⊆ support M)
    (hread : ∀ j < cl.N, ∀ i ∈ C.I,
      (C.x j i 0, C.v j i 0) = sectionPair C.I (low (cl.mark j)) (sign j) β (en j)
        (fun l => cl.read j l t.val) i)
    (hp : Allowed cl.short cl.long W cl.out)
    (hdamp : ∀ z : cl.Slot, z.future = false → ∀ j < z.inner,
      damp t z j = exponent a R β (g (cl.slotLabel z)) cl.short cl.long cl.out C.D j)
    (hband : ∀ z : cl.Slot, z.future = false → cl.slotLabel z ≠ (1,.F) →
      ∃ (s : ℕ) (G : ℕ → ℝ), s ≤ z.inner ∧
        z.product (T t) = travel (F t z) s z.inner ∧
        PastData (F t z) C.D G (z.vector left right) s z.inner A B c d μ (μ/4)
          (cl.long ((cl.slotLabel z).1-1)) ∧
        exp (2*μ*cl.long ((cl.slotLabel z).1-1)) ≤ divisor G 0 (z.inner-s))
    (i : Label) (hi : 1 ≤ i.1) (hne : i ≠ (1,.F)) (hmem : i ∈ C.I) :
    ChainIncoming C i (g i) a R A B c d μ cl.short cl.long W := by
  obtain ⟨z,hz,rfl⟩ := cl.past_slot (hsupp hmem) hi
  obtain ⟨s,G,hst,hprod,ht,hexp⟩ := hband z hz hne
  have hend : z.inner < cl.N := by
    rw [cl.past_inner z hz]
    exact cl.strict (mem_support.mp (cl.slotLabel_mem z))
  have hmatch : cl.Matches t.val := ⟨h.2.1,h.2.2.2.1⟩
  refine chainIncoming_of_solution h hl hr z hz (cl.inner_le z) hend ?_ hp hst hprod
    (hdamp z hz) ht hexp
  intro w
  have hw := (cl.index_past z hz w).trans_lt hend
  rw [arcNode,hread _ hw _ hmem,sectionPair_other (cl.slot_ne_low z w),cl.read_passive hmatch]

end Damping.Sparse
