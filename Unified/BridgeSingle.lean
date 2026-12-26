module

public import Unified.BridgeLaunch
public import Unified.BridgeRealizes
public import Unified.PacketArcScale
public import Weights.ClusterForecastPlan

@[expose] public section

/-! # Opening exactly the clock selected by the return tests -/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open Kirchhoff.Weights.Cluster (spectralParam stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Metric MeasureTheory Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Inverse (Shots threshold)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {g : PastData d K M} {T : Label → ℕ → Directions.Op} {e₀ : ℕ → ℕ} {req : PacketDemand}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁

open Kirchhoff.Unified.Select (transfers connectionPeriod)
open Kirchhoff.Unified.Stage.Bootstrap (EdgeDrift pureWeight)
open Kirchhoff.Weights.Old (Period)
variable {ψ : c.Tight μ z} {k : ℕ}
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₁ H₁ K u.Z
local notation "proposed₀" => d.proposal K M g.state
local notation "table₀" => transfers s.X (factors z) d.ω d.R M (middle S₁ H₁ e₀ M) T proposed₀
local notation "chosen₀" => Weights.Phase.schedule S₁ H₁ e₀ M k

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 850000 in
theorem Prior.single (h : d.Prior u B C e₀ T g) (hw : d.AtPlan u B C)
    (ha : u.PacketControl ψ C d.R) (hmodel : d.Model u M g.state)
    (hsel : Select.Selected route₀ S₁ H₁ e₀ K M T table₀ u.levels.η
      (reserve u.levels.η fees M) k)
    (step : ∀ cl : Clock Bool p (M+1),
      Weights.Phase.outgoing S₁ H₁ chosen₀ = cl.out →
      cl = signedClock s.P p (M+1) S₁ H₁ cl.out →
      Allowed S₁ H₁ (width K) cl.out →
      ∀ (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R V₁ cl.short cl.long)
        (τ : ℕ → ℝ),
      let F := cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
        (g.Y cl z) (g.Z cl) (g.E cl)
      ∀ stop, d.Opened u B C cl F hN hs τ stop →
      ∃ y : PacketShot d c p (M+1), y.Solved u B C chosen₀ ∧ y.Follows u ∧
      StepClose s.a d.R (μ/4) V₁ S₁ H₁ chosen₀ K M (table₀ k) y.transfer u.Z) :
    ∃ y : PacketShot d c p (M+1), y.Solved u B C chosen₀ ∧ y.Follows u ∧
      StepClose s.a d.R (μ/4) V₁ S₁ H₁ chosen₀ K M (table₀ k) y.transfer u.Z := by
  let f := chosen₀
  let out := Weights.Phase.outgoing S₁ H₁ f
  let cl := signedClock s.P p (M+1) S₁ H₁ out
  have ho : Weights.Phase.outgoing S₁ H₁ f = cl.out := rfl
  have hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out := rfl
  have hp : Allowed S₁ H₁ (width K) cl.out := common_allowed S₁ H₁ hsel.bounded
  have hN : 0 < cl.N := cl.center_zero.symm.trans_lt (cl.strict (Nat.succ_pos M))
  have hs : Stage.Schedule s.a d.R V₁ cl.short cl.long := hw.budget.ready.toSchedule
  obtain ⟨_,τ,stop,hop⟩ := h.launch hw ha.past.clearance ha.energy hmodel hcl ho
    hsel.before hp hN hs
  exact step cl ho hcl hp hN hs τ stop hop

end Damping.Clusters.Certified.PacketScale
