module

public import Unified.BridgeProfiles
public import Unified.BridgeOpen

@[expose] public section

/-! # One trial box for each new clock, independent of stage length -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)

namespace PacketScale

variable {d : PacketScale s U w}
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₁ H₁ K u.Z


variable {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PastData d K M}

variable {cl : Clock Bool p (M+1)} {out f : ℕ → ℕ}
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame
local notation "cl₀" => signedClock s.P p (M+1) S₁ H₁ out
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (g.Y cl z) (g.Z cl) (g.E cl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Prior.launch (h : d.Prior u B C e T g)
    (hw : d.AtPlan u B C) (hr : u.Clear d.R) (hen : u.EnergyAt d.R)
    (hm : d.Model u M g.state) (hc : cl = cl₀)
    (ho : Weights.Phase.outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hp : Allowed S₁ H₁ (width K) out)
    (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R V₁ cl.short cl.long) :
    g.Aligned cl ∧ ∃ τ stop, d.Opened u B C cl box₀ hN hs τ stop := by
  obtain ⟨ha,hpre,hq,hcost⟩ := h.profiles hw hc ho he
  have h₁ : cl.short = S₁ := congrArg Clock.short hc
  have h₂ : cl.long = H₁ := congrArg Clock.long hc
  have hf : Allowed cl.short cl.long (width K) cl.out := by
    rw [hc]
    exact hp
  have hi := PastData.inside hm h₁ h₂ hf hq
  have hE := PastData.energy_near hm hw h₁ h₂ hf hen hcost
  exact ⟨ha,hw.open_packets hr hp hc hpre hi hE hN hs⟩

end PacketScale
end Damping.Clusters.Certified
