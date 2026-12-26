module

public import Unified.RetimingHistoryCore
public import Unified.RestoreEntries

@[expose] public section

/-!
# Obtaining the next history from the recovered fixed point

All trajectory-dependent fields below are read at the same trial
point. In particular the energy bound may be obtained directly from
the energy radius of its box.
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

variable {c : Clock Bool p (M+1)} {box : c.Box} {runs : box.box → Run}

local notation "δ₁" => dragOf β ω γ

theorem of_paired
    (y : c.Shot a R β α μ E l T ω δ₁) (t : box.box)
    (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (hτ : c.Centers P b hf τ)
    (hp : c.Paired a R β H E ω δ₁ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => m) (fun t : box.box => t.val) runs)
    (hz : y.z = t.val) (hr : y.r = runs t) (hε : y.ε = 1)
    (hen : ∀ s ≤ c.N, |c.energyAt t.val s - E| ≤ ψ)
    (hq : ∀ k i, c.parameters β y.ε y.z k i ∈ closedBall (β,E) (ν/2))
    (ha : c.Accurate a R α β μ E l T D κ U e K F G (signedTable c.m b X hf) y)
    (u : Passive.PreparedTrial q a R α μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) route) :
    c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y := by
  refine ⟨ho,hε,⟨τ,hτ,?_⟩,?_,hq,ha.lines,ha.pureBound,?_⟩
  · rw [hz,hr]
    exact hp.local_stop t
  · rw [hz]
    exact hen
  rw [hr]
  exact ⟨u⟩

end Kirchhoff.Unified.Stage.Restore.Clock.HistoryData
