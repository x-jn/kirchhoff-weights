module

public import Unified.RetimingHistoryCore
public import Unified.RetimingHistoryGates
public import Unified.ForecastSigned

@[expose] public section

/-!
# Retention of the entire signed induction hypothesis

The time table of centers and every witness to the old companion
condition are reused. The center of the endpoint line equation
is evaluated at the actual retimed parameters.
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

private theorem target_heq {L L' : UniformInverse.Layout (EdgeTypes.K p Bool) (Fin M)}
    {x : Bootstrap.Parameters L (ℝ × ℝ)} {x' : Bootstrap.Parameters L' (ℝ × ℝ)}
    (hm : L' = L) (hx : HEq x' x) (b : Values p) (X : Four n P)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) :
    HEq (Bootstrap.evaluate (signedTable L' b X hf) x')
      (Bootstrap.evaluate (signedTable L b X hf) x) := by
  subst L'
  obtain rfl := eq_of_heq hx
  rfl

variable {c c' : Clock Bool p M} {e' : ℕ → ℕ}
    {y : c.Shot a R β α μ E l T ω (dragOf β ω γ)}
    (h : c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)

include h

theorem retime (hr : Retiming c c') (he : ∀ j < M, e j = e' j)
    (hextra : ∀ j, e' j ≤ W) (ho' : c'.out = Weights.Phase.outgoing c'.short c'.long e') :
    c'.HistoryData X b hf F G q route U e' K W H d m ψ ν D γ (hr.shot y) := by
  refine ⟨ho',h.sign,?_,?_,hr.shot_parameters_mem y h.parameters,?_,
    hr.shot_nodeBound y (signedValue b X hf) h.pureBound,?_⟩
  · obtain ⟨τ,ht,hu⟩ := h.stops
    exact ⟨τ,hr.centers ht,hr.companions (y := y.r) y.equations.agrees hu⟩
  · intro s hs
    rw [hr.shot_energyAt y]
    exact h.energy s (hs.trans_eq hr.N)
  · have ht : hr.reindexState (Bootstrap.target c β y.ε y.z (signedTable c.m b X hf)) =
        Bootstrap.target c' β (hr.shot y).ε (hr.shot y).z (signedTable c'.m b X hf) :=
      eq_of_heq ((hr.reindexState_heq _).trans
        (target_heq hr.m (hr.shot_parameters y) b X hf).symm)
    rw [← ht]
    exact hr.shot_onLines y he h.lines
  obtain ⟨u⟩ := h.prepared
  exact ⟨hr.shot_preparedTrial y he hextra u h.clock ho'⟩

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
