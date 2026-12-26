module

public import Unified.RetimingHistoryCore

@[expose] public section

/-!
# Retaining the chosen preparation

Here the witness is fixed before the new waits are supplied. This also
retains the preparation time when several witnesses are available.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.HistoryData

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference Weights.Inverse Metric
open Damping.Sparse (runTrace)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F G : Periods (S (p := p) (σ := Bool))} {q : Passive.Constants}
    {route : HalfStay.Route} {U τ : ℕ → ℝ} {e : ℕ → ℕ}
    {H d m ψ ν D κ : ℝ} {γ : ℝ → ℝ}

open Weights.Phase (middle)

variable {c c' : Clock Bool p M} {e' : ℕ → ℕ}
    {y : c.Shot a R β α μ E l T ω (dragOf β ω γ)}
    (h : c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)

include h

theorem retain_preparation (hr : Retiming c c') (he : ∀ j < M, e j = e' j)
    (hextra : ∀ j, e' j ≤ W) (ho' : c'.out = Weights.Phase.outgoing c'.short c'.long e')
    (u : Passive.PreparedTrial q a R α μ U c.short c.long e K W M
      (runTrace c β ω γ y.r) (c.reduced a R β ω (dragOf β ω γ) y.r) route) :
    ∃ v : Passive.PreparedTrial q a R α μ U c'.short c'.long e' K W M
      (runTrace c' β ω γ (hr.shot y).r)
      (c'.reduced a R β ω (dragOf β ω γ) (hr.shot y).r) route,
      v.t = u.t ∧ v.Q = u.Q ∧ HEq v.X u.X ∧ HEq v.P u.P ∧
      (v.b,v.L,v.C,v.T,v.m,v.J,v.M,v.ε,v.κ,v.B,v.Y,v.r,v.θ,v.c) =
      (u.b,u.L,u.C,u.T,u.m,u.J,u.M,u.ε,u.κ,u.B,u.Y,u.r,u.θ,u.c) := by
  have hc : Retiming c c' := Retiming.of_outgoing hr.tag hr.short hr.long h.clock ho' he
  have hn : c.N = middle c.short c.long e M := by
    unfold Clock.N Clock.center
    rw [h.clock]
    rfl
  rw [← hr.short, ← hr.long, hr.shot_reduced y]
  exact ⟨Retiming.preparedTrial_active he hextra u (runTrace c' β ω γ (hr.shot y).r).active
    (fun _ hs => hc.shot_trace_active y (hs.trans_eq hn.symm)), rfl, rfl, HEq.rfl, HEq.rfl, rfl⟩

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
