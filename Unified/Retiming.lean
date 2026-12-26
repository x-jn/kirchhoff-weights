module

public import Unified.RetimingBound
public import Unified.RetimingLines
public import Unified.RetimingSlot
public import Unified.RetimingPrepared
public import Damping.SparseTrace

@[expose] public section

/-!
# Retiming a completed physical shot

The replacement clock may use arbitrary future waits. Its outgoing
counts must agree only on the completed edges. Given a prepared old
trace, the same preparation constants and the same guide work on the
replacement clock if the new extra counts stay in the allowed range.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade
open Weights.Phase (middle)
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c c' : Clock σ p M}
    (h : Retiming c c') {a R β α μ E d T : ℝ} {ω δ : Label → ℝ}
    {q : Passive.Constants} {V : ℕ → ℝ} {e e' : ℕ → ℕ}
    {γ : ℝ → ℝ} {z : HalfStay.Route}
    (y : c.Shot a R β α μ E d T ω δ)

private theorem ext_shot {y₁ y₂ : c.Shot a R β α μ E d T ω δ}
    (hz : y₁.z = y₂.z) (hr : y₁.r = y₂.r) (he : y₁.ε = y₂.ε) : y₁ = y₂ := by
  cases y₁
  cases y₂
  dsimp only at hz hr he
  subst_vars
  rfl

include h

theorem shot_symm : h.symm.shot (h.shot y) = y :=
  ext_shot (eq_of_heq ((h.symm.path_heq (h.path y.z)).trans (h.path_heq y.z))) rfl rfl

theorem shot_trans {c'' : Clock σ p M} (g : Retiming c' c'') :
    g.shot (h.shot y) = (h.trans g).shot y :=
  ext_shot (eq_of_heq (((g.path_heq (h.path y.z)).trans (h.path_heq y.z)).trans
    ((h.trans g).path_heq y.z).symm)) rfl rfl

theorem shot_passive_at (b : c.Slot) (u : b.Local c.N) :
    (h.shot y).z.2.1 (h.slot b) (h.localTime b u) = y.z.2.1 b u :=
  h.passive_at y.z b u

theorem shot_transfer (b : c.Slot) :
    c'.transfer a R β ω δ (h.shot y).r (h.slot b) = c.transfer a R β ω δ y.r b := by
  rw [Clock.transfer, Clock.transfer, h.shot_reduced y, h.slotLabel]

theorem shot_exponentAt (b : c.Slot) {s : ℕ} (hs : s ≤ c.N) :
    c'.exponentAt a R δ (h.shot y).r (h.slot b) s = c.exponentAt a R δ y.r b s := by
  rw [Clock.exponentAt, Clock.exponentAt, h.drag a R δ hs, h.slotLabel, h.shot_r]

theorem shot_cost_le {s : ℕ} (hs : s ≤ c.N) :
    c'.cost a R δ (h.shot y).r s = c.cost a R δ y.r s :=
  h.cost a R δ y.r hs

theorem shot_trace_active {s : ℕ} (hs : s < c.N) :
    (runTrace c' β ω γ (h.shot y).r).active s = (runTrace c β ω γ y.r).active s :=
  congrArg activeAt (h.owner hs)

theorem shot_trace_support :
    (runTrace c' β ω γ (h.shot y).r).modes = (runTrace c β ω γ y.r).modes := rfl

def shot_preparedTrial (he : ∀ j < M, e j = e' j) (hextra : ∀ j, e' j ≤ W)
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W M
      (runTrace c β ω γ y.r) (c.reduced a R β ω δ y.r) z)
    (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (ho' : c'.out = Weights.Phase.outgoing c'.short c'.long e') :
    Passive.PreparedTrial q a R α μ V c'.short c'.long e' K W M
      (runTrace c' β ω γ (h.shot y).r) (c'.reduced a R β ω δ (h.shot y).r) z := by
  have hc : Retiming c c' := of_outgoing h.tag h.short h.long ho ho' he
  have hn : c.N = middle c.short c.long e M := by
    unfold Clock.N Clock.center
    rw [ho]
    rfl
  rw [← h.short, ← h.long, h.shot_reduced y]
  exact preparedTrial_active he hextra u (runTrace c' β ω γ (h.shot y).r).active
    (fun _ hs => hc.shot_trace_active y (hs.trans_eq hn.symm))

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
