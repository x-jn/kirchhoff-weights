module

public import Unified.Retiming
public import Unified.InverseIdealClock
public import Unified.InverseReference
public import Unified.TrialRecover

@[expose] public section

/-!
# Information retained from each signed physical shot

The companion on every old step, the line equations, the pure-radius
estimate and the prepared transfer certificate all use one solved
path.  The closed ball has radius ν/2 so that the other half of the
trial radius is available to the next extension.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference Weights.Inverse Metric
open Damping.Sparse (runTrace)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}

structure HistoryData (c : Clock Bool p M) (X : Four n P) (b : Values p)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r)
    (F G : Periods (S (p := p) (σ := Bool)))
    (q : Passive.Constants) (route : HalfStay.Route) (U : ℕ → ℝ)
    (e : ℕ → ℕ) (K W : ℕ) (H d m ψ ν D : ℝ) (γ : ℝ → ℝ)
    (y : c.Shot a R β α μ E l T ω (dragOf β ω γ)) : Prop where
  clock : c.out = Weights.Phase.outgoing c.short c.long e
  sign : y.ε = 1
  stops : ∃ τ, c.Centers P b hf τ ∧ ∀ k (i j : c.Time k), j.val = i.val + 1 →
    c.Companion a R β H E ω (dragOf β ω γ) (localFreq a f g b) U 1
      (fun _ => T) τ (fun _ => d) (fun _ => m) y.z k i j
      (y.r.x (c.stamp k i)) (y.r.v (c.stamp k i)) (y.r.D (c.stamp k i))
  energy : ∀ s ≤ c.N, |c.energyAt y.z s - E| ≤ ψ
  parameters : ∀ k i, c.parameters β y.ε y.z k i ∈ closedBall (β,E) (ν/2)
  lines : OnLines c.m I F G (c.bandsAt a R β ω (dragOf β ω γ) e K y.r)
    (Bootstrap.target c β y.ε y.z (signedTable c.m b X hf)) y.z.1
  pureBound : Bootstrap.bound c a R α β U y.ε y.z (signedTable c.m b X hf) D
  prepared : Nonempty (Passive.PreparedTrial q a R α μ U c.short c.long e K W M
    (runTrace c β ω γ y.r) (c.reduced a R β ω (dragOf β ω γ) y.r) route)

namespace HistoryData

variable {c : Clock Bool p M} {X : Four n P} {b : Values p}
    {hf : ∀ r, (P r).b.frame = CutFrame.frame r} {F G : Periods (S (p := p) (σ := Bool))}
    {q : Passive.Constants} {route : HalfStay.Route} {U : ℕ → ℝ}
    {e : ℕ → ℕ} {H d m ψ ν D : ℝ} {γ : ℝ → ℝ}
    {y : c.Shot a R β α μ E l T ω (dragOf β ω γ)}
    (h : c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)

include h

theorem allowed : Allowed c.short c.long W c.out := by
  rw [h.clock]
  obtain ⟨u⟩ := h.prepared
  exact Weights.Phase.common_allowed _ _ u.extra

theorem energy_all (s : ℕ) : |c.energyAt y.z s - E| ≤ ψ := by
  have ht := h.energy (min s c.N) (min_le_right _ _)
  simpa only [Clock.energyAt, min_eq_left (min_le_right s c.N)] using ht

end HistoryData
end Kirchhoff.Unified.Stage.Restore.Clock
