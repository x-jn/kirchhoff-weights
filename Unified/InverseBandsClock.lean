module

public import Unified.InversePredecessor
public import Damping.SparseProductsClose
public import Weights.PhaseData

@[expose] public section

/-!
# The old line data on the actual signed clock

Transfer differences are requested only at passive times before
the extension, with the ratio of the two frequency scales bounded.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Cascade.EdgeTypes Cascade.Products Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Inverse Weights.Phase
open Damping.Waits (nodeGen nodeGen_mono nodeGen_middle)
open Bootstrap (old)

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {e : ℕ → ℕ} {T U : Label → ℕ → Op} {B d θ μ A α a R : ℝ} {V : ℕ → ℝ}
    {P Q : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}

abbrev previous : Clock σ p M := ⟨c.tag,c.short,c.long,c.out⟩

def CommonSteps (e : ℕ → ℕ) (K : ℕ) (a R α A : ℝ) (V : ℕ → ℝ)
    (T U : Label → ℕ → Op) : Prop :=
  ∀ b : c.Slot, b.markIndex < M → ∀ j < c.center M,
    let i := c.slotLabel b
    (j < pastStop c.short c.long e i ∨ futureStart c.short c.long e i ≤ j) →
    i.1 ≤ nodeGen c.short c.long c.out j + K + 1 →
    ‖T i j - U i j‖ ≤ A * weight a R α V c.short c.long c.out K M j

theorem predecessor_label (b : c.Slot) (hb : b.markIndex < M) :
    c.previous.slotLabel (b.predecessor hb) = c.slotLabel b := rfl

private theorem change_axis {n j : ℕ} {v : Plane} {X X' Y Y' : Op}
    {d w : ℕ → ℝ} (hn : n = j) (hx : X = X') (hy : Y = Y')
    (h : d j * ‖axis X' v - axis Y' v‖ ≤ w j) :
    d n * ‖axis X v - axis Y v‖ ≤ w n := by
  rw [hn,hx,hy]
  exact h

theorem retained_angles
    (hw : AngleReady a R α V c.short c.long K W A B d (boundaryCost B d μ α A) 1)
    (he : ∀ j, e j ≤ W) (hclock : outgoing c.short c.long e = c.out)
    (hK : 2 ≤ K) (hr : Prepared r K) (hB : 0 < B) (hd : 0 < d) (hA : 0 ≤ A)
    (hα : 0 < α) (hμ : α < 4*μ) (hrate : PreparationRate r μ)
    (ht : PreparedBands r c.short c.long e K M T B d θ μ)
    (hu : PreparedBands r c.short c.long e K (M+1) U B d θ μ)
    (hT : ∀ i ∈ support M, ∀ j, (T i j).det = 1)
    (hU : ∀ i ∈ support (M+1), ∀ j, (U i j).det = 1)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ b : c.Slot, b.future = false →
      r.U (c.slotLabel b) (introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) = ofPairOp (Q (c.m.kind b.edge) b.pair))
    (hc : c.CommonSteps e K a R α A V T U)
    (b : c.Slot) (hb : b.markIndex < M) :
    radius a R V c.short c.long c.out b.inner *
      ‖axis ((b.predecessor hb).product (c.previous.bandProducts e K T)) (b.vector P Q) -
        axis (b.product (c.bandProducts e K U)) (b.vector P Q)‖ ≤
      weight a R α V c.short c.long c.out K M b.inner := by

  have hm : c.slotLabel b ∈ support M := c.previous.slotLabel_mem (b.predecessor hb)
  have hcommon := hc _ hb
  unfold center at hcommon
  rw [← hclock] at hcommon
  conv_lhs => lhs; rw [← hclock]
  conv_rhs => rw [← hclock]
  cases hside : b.future with
  | false =>
    have hi := (c.slotLabel_intro b hside).2
    have hle : introEdge (c.slotLabel b) ≤ M := by rw [hi]; exact Nat.le_of_lt_succ b.edge.isLt
    have hinner : b.inner = pastStop c.short c.long e (c.slotLabel b) := by
      rw [c.slot_inner,hside,pastStop,hi,common_middle,hclock]
      rfl
    obtain ⟨hv,hv'⟩ := c.slot_past_endpoint (Q := Q) b hside hl (hp b hside)
    refine change_axis hinner
      ((c.previous.bandProducts_past e K T (b.predecessor hb) hside).trans
        (congrArg (pastProduct c.short c.long e K T) (c.predecessor_label b hb)))
      (c.bandProducts_past e K U b hside) ?_
    refine retained_intro hw he hK hr hB hd hA ht hu hle hv hv' ?_
    intro j hj hj'
    exact hcommon j (hj'.trans_le ((middle_strict c.short c.long e).monotone hle))
      (Or.inl hj') (past_generation _ _ _ _ _ _ (Finset.mem_Ico.mpr ⟨hj,hj'⟩))

  | true =>
    have hi := (c.slotLabel_remove b hside).2
    have hlt : removeEdge (c.slotLabel b)+1 < M := by
      rw [hi]
      simpa only [Passive.Slot.markIndex,hside,ite_true] using hb
    have hinner : b.inner = futureStart c.short c.long e (c.slotLabel b) := by
      rw [c.slot_inner,hside,futureStart,hi,common_middle,hclock]
      rfl
    obtain ⟨hv,hv'⟩ := c.slot_future_endpoint (P := P) b hside hq (hf b hside)
    refine change_axis hinner
      ((c.previous.bandProducts_future e K T (b.predecessor hb) hside).trans
        (congrArg (futureProduct c.short c.long e K M T) (c.predecessor_label b hb)))
      (c.bandProducts_future e K U b hside) ?_
    refine retained_remove hw he hK hr hB hd hA ht hu hlt hv hv' hα hμ hrate
      (hT _ hm) (hU _ (c.slotLabel_mem b)) ?_
    intro j hj hj'
    have hle : endMark K M (c.slotLabel b) ≤ M := min_le_right ..
    have hgen := nodeGen_mono c.short c.long (outgoing c.short c.long e) hj
    rw [futureStart,common_middle,nodeGen_middle,removal_gen] at hgen
    exact hcommon j (hj'.trans_le ((middle_strict c.short c.long e).monotone hle))
      (Or.inr hj) (by omega)

end Kirchhoff.Unified.Stage.Restore.Clock
