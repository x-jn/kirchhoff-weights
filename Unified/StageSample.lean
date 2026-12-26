module

public import Unified.StageBands
public import Unified.StageLossSampling
public import Unified.ForecastVelocity
public import Unified.ForecastCenter
public import Unified.ForecastScale

@[expose] public section

/-!
# A single observation on the appended edge

The model phase, state and local clock all refer to the selected
integer. Every frequency is measured in units of the source of
this edge. The coefficient and the two losses are those of the
actual trace and the old damped prediction.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Finset Damping.Waits Damping.Arcs
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W j : ℕ} (c : Clock σ p (M+1))
    (g : Forecast.Start) {a R α μ : ℝ} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {F : Trace Label} {A : Label → ℕ → Op} {z : HalfStay.Route} {q : Passive.Constants}

def traceCharge (a R : ℝ) (F : Trace Label) (j : ℕ) : ℝ :=
  loss F.modes (fun i => damping a R F.base (F.friction (F.frequency i))
    c.short c.long c.out j) (F.v j) 0 (F.duration j)

structure Sample (a R : ℝ) (K : ℕ) (F : Trace Label) (j : ℕ) (x : Loss.New M) : Prop where
  edge : j ∈ Ico (c.center M) c.N
  scale : g.b = Forecast.edge a R F.base F.frequency F.friction K M
  support : F.modes = Restore.support (M+1)
  modes : (activeAt M ∪ x.b.old) ∪ x.J = F.modes
  data : x.b = g.b
  orbit : x.p = Forecast.leg g.b g.P g.Q g.z (c.out M) (j-c.center M)
  state : x.s = g.state (c.out M) (j-c.center M)
  position : x.x = F.x j
  velocity : x.v = F.v j
  time : x.D = F.duration j

namespace Sample

variable {c g} {x : Loss.New M} (h : c.Sample g a R K F j x)
include h

theorem coeff : x.coeff = F.coefficient j := by
  unfold Loss.New.coeff Trace.coefficient
  rw [h.modes,h.position,h.data,h.scale]
  rfl

theorem old : x.b.old = Forecast.oldLabels K M := by
  rw [h.data,h.scale]
  rfl

theorem recent {i : Label} (hi : i ∈ x.J) :
    introEdge i ≤ M ∧ M/4 ≤ i.1+K+2 := by
  have ho : i ∉ x.b.old := fun h₁ =>
    Finset.disjoint_left.mp x.disjoint (Finset.subset_union_right h₁) hi
  have hs : i ∈ Restore.support (M+1) := by rw [← h.support,← h.modes]; exact Finset.subset_union_right hi
  rw [h.old,Forecast.mem_old] at ho
  exact ⟨Nat.le_of_lt_succ (mem_support.mp hs),by omega⟩

theorem node : nodeGen c.short c.long c.out j = M/4 :=
  nodeGen_of_edge c.short c.long c.out (mem_Ico.mp h.edge).1 (mem_Ico.mp h.edge).2

theorem reference : x.reference = g.newLoss (c.out M) (j-c.center M) := by
  rw [Loss.New.reference,h.orbit,h.state,h.data]
  rfl

theorem drag {i : Label} (hi : 0 < F.frequency i) :
    x.b.d i = damping a R F.base (F.friction (F.frequency i)) c.short c.long c.out j := by
  rw [h.data,h.scale,Forecast.edge]
  exact Forecast.physical_stage _ _ _ _ _ _ _ _ hi h.node

theorem actual (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A z) :
    x.actual = c.traceCharge a R F j := by
  have hr : rate F.modes x.b.d (F.v j) =
      rate F.modes (fun i => damping a R F.base (F.friction (F.frequency i))
        c.short c.long c.out j) (F.v j) := by
    funext t
    unfold rate
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    rw [h.support] at hi
    rw [h.drag ((u.bounds i (mem_support.mp hi)).pos u.uniform.damping.toReady.toSchedule)]
  rw [Loss.New.actual,h.modes,h.velocity,h.time,traceCharge,loss,loss,hr]

end Sample
end Kirchhoff.Unified.Stage.Restore.Clock
