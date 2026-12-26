module

public import Unified.RetimingRead
public import Unified.RestoreFinite

@[expose] public section

/-!
# The solved equations under a change of unused waits

All terms with a physical time unit are compared at a source of the
old finite chain.  In the passive equations this follows from the
existence of the next local coordinate.  The reduced maps have a
common identity tail, so their equality holds without a time cutoff.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair Op asPair)
open Weights.Inverse (Times node)

variable {σ : Type} {p M : ℕ} {c c' : Clock σ p M} (h : Retiming c c')
    {a R β α μ E d T : ℝ} {ω δ : Label → ℝ}
    {s : ℕ} {r : Run} {ε : ℕ → ℝ}

include h

theorem unit (a R : ℝ) (hs : s ≤ c.N) : c'.unit a R s = c.unit a R s := by
  rw [Clock.unit, Clock.unit, h.generation hs]

theorem drag (a R : ℝ) (δ : Label → ℝ) (hs : s ≤ c.N) :
    c'.drag a R δ s = c.drag a R δ s := by
  funext l
  rw [Clock.drag, Clock.drag, h.unit a R hs]

theorem cost (a R : ℝ) (δ : Label → ℝ) (r : Run) (hs : s ≤ c.N) :
    c'.cost a R δ r s = c.cost a R δ r s := by
  rw [Clock.cost, Clock.cost, h.drag a R δ hs]

theorem reduced (a R β : ℝ) (ω δ : Label → ℝ) (r : Run) :
    c'.reduced a R β ω δ r = c.reduced a R β ω δ r := by
  funext l s
  rw [Clock.reduced, Clock.reduced, h.N]
  split
  next hs => rw [h.unit a R hs.le]
  · rfl

theorem stopped (ht : c.Stopped a R ω ε r) : c'.Stopped a R ω ε r := by
  intro s hs
  rw [h.N] at hs
  rw [h.unit a R hs.le, h.omitted (show s + 1 ≤ c.N from hs)]
  exact ht s hs

variable [NeZero p] {z : c.Path}

theorem launched (hz : c.Matches z) (hl : c.Launched a R β ω δ ε z r) :
    c'.Launched a R β ω δ ε (h.path z) r := by
  intro s hs
  rw [h.N] at hs
  rw [h.drag a R δ hs.le, h.state hz ε hs.le]
  simp only [h.unit a R hs.le]
  exact hl s hs

omit h in
private def output (w : Window σ p M) (r : Run) : w.layout.States S := fun e i j =>
  r.endPair (node w.layout e i.val) (kept p w.tag e.val (side (i.val + 1)) j)

theorem activeOut (r : Run) : HEq (c'.activeOut r) (c.activeOut r) := by
  have he : (⟨window c',output (window c') r⟩ : Σ w : Window σ p M, w.layout.States S) =
      ⟨window c,output (window c) r⟩ :=
    congrArg (fun w => (⟨w,output w r⟩ : Σ w : Window σ p M, w.layout.States S)) h.window_eq
  exact (Sigma.mk.inj he).2

theorem equations (he : c.Equations a R β ω δ z r) :
    c'.Equations a R β ω δ (h.path z) r := by
  refine ⟨h.preserves_matches he.agrees, ?_, ?_, ?_⟩
  · exact (h.path_apply (fun w x => Weights.Inverse.Orbit w.layout (output w r) x.1) z).mpr
      he.active
  · have hf := h.path_apply (fun w x => ∀ b : w.Slot, ∀ u v : b.Local w.N,
        b.index v = b.index u + 1 →
        x.2.1 b v = asPair (Passive.physical
          (c.reduced a R β ω δ r (kept p w.tag b.edge.val b.future b.pair))
          (fun s => c.drag a R δ s (kept p w.tag b.edge.val b.future b.pair) * r.D s)
          (b.index u) (asPair.symm (x.2.1 b u)))) z
    intro b u v huv
    have hs : b.index u < c.N := by
      have ht := b.index_le (c'.inner_le b) v
      exact huv.symm.le.trans (ht.trans_eq h.N)
    simp only [Clock.transfer, Passive.physical, Clock.exponentAt,
      h.reduced, h.drag a R δ hs.le]
    exact hf.mpr he.passive b u v huv
  · have hf := h.path_apply (fun w x => ∀ n : Fin w.N,
        x.2.2 n.succ = x.2.2 n.castSucc - c.cost a R δ r n.val) z
    intro n
    have hs : n.val < c.N := n.isLt.trans_eq h.N
    rw [h.cost a R δ r hs.le]
    exact hf.mpr he.account n

/-- Reindex an already solved path without changing the underlying run. -/
def shot (y : c.Shot a R β α μ E d T ω δ) : c'.Shot a R β α μ E d T ω δ where
  z := h.path y.z
  r := y.r
  ε := y.ε
  launch := h.launched y.equations.agrees y.launch
  stop := h.stopped y.stop
  equations := h.equations y.equations
  first := (h.first _).trans y.first
  orientation := y.orientation
  root := by rw [h.margin y.equations.agrees (Nat.zero_le _)]; exact y.root
  small := h.small y.small
  past := h.prepared y.past
  duration := fun s hs => y.duration s (hs.trans_eq h.N)

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
