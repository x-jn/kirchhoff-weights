module

public import Unified.StageMeasurements
public import Unified.BootstrapPhase
public import Damping.SparseTrace
public import Unified.TrialModel
public import Unified.RestoreGates

@[expose] public section

/-!
# Phase comparison before preparation of any bands

At this point the test label need not have been introduced. Its
operator is determined by the physical coefficient of the entire
earlier prefix, independently of which labels were then active.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Measurements

open Cascade Cascade.Directions Damping.Waits
open Damping.Transfer.Modal (Trace)
open Weights.Phase (mem_retained common_middle)

variable {σ : Type} {p M K f : ℕ} {c : Clock σ p (M+1)} {g : Forecast.Start}
    {a R α μ β : ℝ} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {κ : Loss.Compact} {q : Loss.Input} {F G : Trace Label}

theorem old_transfers
    (h : c.Measurements g κ q a R α μ V K f F G)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hkg : ∀ i, Passive.Test a R F.base (F.friction (F.frequency i)) (F.frequency i) q.L i.1) :
    Bootstrap.OldTransfers a R α F.base q.L q.J (κ.radius a μ) V c.short c.long e K M
      F.frequency (fun i => F.friction (F.frequency i)) F.duration G.duration
      (fun i => G.plane a R (G.frequency i) c.short c.long c.out (c.center M))
      (fun i => F.plane a R (F.frequency i) c.short c.long c.out c.N) := by
  intro i m hi s hs ht
  rw [common_middle,← he] at hs ht
  have hj : s < c.center M := ht.trans_le (c.strict.monotone (mem_retained.mp hi).2)
  obtain ⟨x,hx,hr,_,hd,hred⟩ := h.earlier s hj
  rw [← he,← nodeGen_of_edge _ _ _ hs ht]
  refine ⟨hkg i,_,x,hx.base,hr,hd,hred,hx.stop.symm,hx.earlier.symm,?_,?_⟩
  · have hn := hj.trans_le (c.strict.monotone (Nat.le_succ M))
    dsimp only
    rw [Trace.plane,Damping.Transfer.plane_eq _ hn,
      Loss.Old.actualReduced,Damping.Arcs.curve,
      Damping.Sparse.stopped_extension x.left.control.continuousOn x.hit.mem,
      hx.modes,hx.actual,hx.base,hx.stop]
    rfl
  · dsimp only
    rw [Trace.plane,Damping.Transfer.plane_eq _ hj,
      Trace.reduced,Damping.Transfer.reducedStep,Trace.period,Trace.coefficient,
      Loss.Old.modelReduced,Damping.Arcs.curve,
      Damping.Sparse.stopped_extension x.right.control.continuousOn x.hit'.mem,
      hx.modes,hx.model,hx.base,hx.earlier,Loss.pad_stiffness hx.support,
      hx.frequencies,hx.friction,hx.same]
    rfl

open Damping.Sparse (runTrace reduced_eq_trace)

theorem old_transfers_shot [NeZero p] {ω : Label → ℝ} {γ : ℝ → ℝ}
    {y r : Run} {x : c.Path} {z : c.before.Path} {ε ε' : ℕ → ℝ}
    (h : c.Measurements g κ q a R α μ V K f (runTrace c β ω γ y)
      (runTrace c.before β ω γ r))
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hkg : ∀ i, Passive.Test a R β (γ (ω i)) (ω i) q.L i.1)
    (hl : c.Launched a R β ω (dragOf β ω γ) ε x y)
    (ht : c.Stopped a R ω ε y)
    (hl' : c.before.Launched a R β ω (dragOf β ω γ) ε' z r)
    (ht' : c.before.Stopped a R ω ε' r) :
    Bootstrap.OldTransfers a R α β q.L q.J (κ.radius a μ) V c.short c.long e K M
      ω (fun i => γ (ω i)) y.D r.D
      (c.before.reduced a R β ω (dragOf β ω γ) r)
      (c.reduced a R β ω (dragOf β ω γ) y) := by
  rw [reduced_eq_trace hl ht,reduced_eq_trace hl' ht']
  exact h.old_transfers he hkg

end Kirchhoff.Unified.Stage.Restore.Clock.Measurements
