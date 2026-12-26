module

public import Unified.StageSample
public import Unified.StagePadding
public import Unified.StagePassiveBox
public import Unified.StagePassiveArc
public import Damping.SparseTransmission

@[expose] public section

/-!
# Old arc data on the common prefix

One chronological sample controls both the energy and the two
passive transfer products. The old stop uses the enlarged finite
set only inside the comparison. Its actual energy and previously
measured operator agree with the padded ones.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Waits Damping.Arcs
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W j : ℕ} (c : Clock σ p (M+1))
    {a R α μ : ℝ} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {F G : Trace Label} {A U : Label → ℕ → Op} {z : HalfStay.Route} {q : Passive.Constants}

structure OldSample (a R : ℝ) (V : ℕ → ℝ) (F G : Trace Label) (j : ℕ)
    (x : Loss.Old (radius a R V c.short c.long c.out j)) : Prop where
  time : j < c.center M
  support : G.modes ⊆ F.modes
  modes : x.I ∪ x.A = F.modes
  base : x.β = F.base
  same : G.base = F.base
  frequencies : G.frequency = F.frequency
  friction : G.friction = F.friction
  drag : x.d = fun i => damping a R F.base (F.friction (F.frequency i)) c.short c.long c.out j
  actual : x.x = F.x j
  velocity : x.v = F.v j
  model : x.y = Loss.pad G.modes (G.x j)
  speed : x.w = Loss.pad G.modes (G.v j)
  stop : x.t = F.duration j
  earlier : x.s = G.duration j

namespace OldSample

variable {c} {x : Loss.Old (radius a R V c.short c.long c.out j)}
    (h : c.OldSample a R V F G j x)
include h

theorem charges : c.traceCharge a R F j = x.actual ∧ c.traceCharge a R G j = x.reference := by
  constructor
  · rw [Loss.Old.actual,h.modes,h.drag,h.velocity,h.stop]
    rfl
  · rw [Loss.Old.reference,h.modes,h.drag,h.speed,h.earlier,Loss.pad_loss h.support,
      traceCharge,h.same,h.frequencies,h.friction]

theorem current (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e) {i : Label}
    (hi : introEdge i < M+1) :
    A i j = ofPairOp (x.actualReduced (Real.sqrt F.base * F.friction (F.frequency i) / F.frequency i)
      (F.frequency i / Damping.Waits.freq R a (nodeGen c.short c.long c.out j))) := by
  have hj := h.time.trans_le (c.strict.monotone (Nat.le_succ M))
  rw [u.reduced i hi,Weights.Phase.common_middle,← he,Trace.plane,Damping.Transfer.plane_eq _ hj,
    Loss.Old.actualReduced,curve,Damping.Sparse.stopped_extension x.left.control.continuousOn x.hit.mem,
    h.modes,h.actual,h.base,h.stop]
  rfl

theorem previous (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e) {i : Label}
    (hi : introEdge i < M) :
    U i j = ofPairOp (x.modelReduced (Real.sqrt F.base * F.friction (F.frequency i) / F.frequency i)
      (F.frequency i / Damping.Waits.freq R a (nodeGen c.short c.long c.out j))) := by
  rw [u.reduced i hi,Weights.Phase.common_middle,← he,Trace.plane,Damping.Transfer.plane_eq _ h.time,
    Trace.reduced,Damping.Transfer.reducedStep,Trace.period,Trace.coefficient,
    Loss.Old.modelReduced,curve,
    Damping.Sparse.stopped_extension x.right.control.continuousOn x.hit'.mem,
    h.modes,h.model,h.base,h.earlier,Loss.pad_stiffness h.support,h.frequencies,h.friction,h.same]
  rfl

theorem old_step {L J E : ℝ}
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A z)
    (v : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e) {i : Label}
    (hi : introEdge i < M)
    (hk : Passive.Test a R F.base (F.friction (F.frequency i)) (F.frequency i) L i.1)
    (ht : x.Trial a R α L (c.trialWeight a R α V K j) E J c.short)
    (hd : |durationLip x.H x.T x.m x.ν| ≤ L) (hr : |reducedLip x.H x.T x.m x.ν| ≤ L) :
    Passive.OldStep a R α F.base (F.friction (F.frequency i)) (F.frequency i) L J E
      (c.trialWeight a R α V K j) c.short i.1 (nodeGen c.short c.long c.out j)
      (F.duration j) (G.duration j) (A i j) (U i j) :=
  ⟨hk,_,x,h.base,ht,hd,hr,h.stop.symm,h.earlier.symm,
    h.current u he (hi.trans (Nat.lt_succ_self M)),h.previous v he hi⟩

end OldSample
end Kirchhoff.Unified.Stage.Restore.Clock
