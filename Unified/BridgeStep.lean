module

public import Unified.BridgeFinish
public import Unified.BridgeSingle
public import Unified.PacketArcPrior
public import Weights.ClusterForecastEdge

@[expose] public section

/-! # All admissible choices give a genuine extension of the packet path -/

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
set_option maxHeartbeats 1100000 in
theorem Prior.proposal (h : d.Prior u B C e₀ T g) (hw : d.AtPlan u B C)
    (ha : u.PacketControl ψ C d.R)
    (hn : u.PacketNew C d.R)
    (harcs : ArcScale s.a d.R (μ/4) s.A c.H c.T u.ψ S₁)
    (hz : Weights.Cluster.packetDrift (Arcs.ceiling c.H) c.T s.A ≤ b.Z)
    (hmodel : d.Model u M g.state) :
    d.AtProposal u B C (fun _ _ x => x.Follows u) M e₀ T g.state := by
  intro k hsel hprot hnear
  apply h.single hw ha hmodel hsel
  intro cl ho hcl hp hN hs τ _F stop hop
  obtain ⟨hh,hnew,hal⟩ := h.new_edge (hN := hN) (hs := hs) (k := stop) hw ha.past hcl ho hsel.before
    hsel.bounded hop hmodel ha.past.clearance hn ha.rates.large ha.rates.gain ha.rates.duration
  exact h.finish (hN := hN) (hs := hs) (stop := stop) hw ha hz hsel hprot hnear ho hcl hp hmodel hop hh hnew hal
    (h.active_shots (hN := hN) (hs := hs) (stop := stop) hw ha.rates ha.past harcs ha.energy hsel.bounded ho hsel.before hcl hmodel hop)

end Damping.Clusters.Certified.PacketScale
