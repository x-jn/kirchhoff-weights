module

public import Unified.StageOldTransfers
public import Unified.TrialPlan

@[expose] public section

/-!
# Transfer comparisons from an earlier solved shot

The trial survey already gives the old measurements, before any
prepared trial is chosen. The same two launches identify its two
coefficient curves with the actual reduced transfers. The preparation
of the new bands can therefore use this estimate directly.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Sparse (runTrace)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M f : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e : ℕ → ℕ}
    {σ : Type} {cl : Clock σ p (M+1)} {g : Forecast.Start}
    {X : Type*} {x : X → cl.Path} {runs : X → Run}
    {T τ d m ε ε' : ℕ → ℝ} {r : Run} {y : cl.before.Path}

local notation "β₀" => (1/2000 : ℝ)
local notation "δ₀" => dragOf β₀ ω γ

theorem Plan.AtScale.hold (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1)
    (he : Weights.Phase.outgoing cl.short cl.long e = cl.out)
    (hy : cl.Passage s.a R β₀ ω δ₀ ε T τ d m x runs)
    (hsurvey : ∀ t, cl.Measurements g u.κ u.j s.a R (μ/4) μ (s.trialU R) K f
      (runTrace cl β₀ ω γ (runs t)) (runTrace cl.before β₀ ω γ r))
    (hl : cl.before.Launched s.a R β₀ ω δ₀ ε' y r)
    (ht : cl.before.Stopped s.a R ω ε' r) :
    ∀ t, Bootstrap.OldTransfers s.a R (μ/4) β₀ u.j.L u.j.J (u.κ.radius s.a μ)
      (s.trialU R) cl.short cl.long e K M ω (fun i => γ (ω i)) (runs t).D r.D
      (cl.before.reduced s.a R β₀ ω δ₀ r) (cl.reduced s.a R β₀ ω δ₀ (runs t)) := by
  have hk := ((hw.frequencies ω hω).tests b.constants hw.transfer
    ((le_max_left _ _).trans u.secondary.freq)).2
  exact fun t => (hsurvey t).old_transfers_shot he.symm hk (hy.launch t) (hy.stop t) hl ht

end Damping.Clusters.Certified
