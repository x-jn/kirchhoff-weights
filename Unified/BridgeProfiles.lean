module

public import Unified.BridgePrior
public import Damping.SpectralPacketPrefix

@[expose] public section

/-! # Old entries, including the common endpoint, of the packet trial box -/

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

open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Unified.Stage.Bootstrap (Prefix)
open Metric

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Prior.profiles (h : d.Prior u B C e T g)
    (hw : d.AtPlan u B C) (hc : cl = cl₀)
    (ho : Weights.Phase.outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j) :
    g.Aligned cl ∧
    Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ (g.Y cl z) ref₀ (g.model cl) ∧
    (∀ j : Fin (M+1), j.val < M → ∀ i, g.model cl j i ∈ closedBall (β₁,E₁) (u.ν/2)) ∧
    (∀ i < cl.center M, 0 ≤ g.loss i ∧ g.loss i ≤
      c.packetCost * Stage.radius s.a d.R V₁ cl.short cl.long cl.out i) := by
  cases h with
  | zero =>
    refine ⟨PastData.empty_aligned cl,PastData.empty_prefix u d cl,
      fun _ hj => (Nat.not_lt_zero _ hj).elim,?_⟩
    rw [cl.center_zero]
    exact fun i hi => (Nat.not_lt_zero i hi).elim
  | step hx hf _ _ _ =>
    have hr := hx.toValid.retained hc ho he
    exact ⟨hx.toValid.aligned hr,hx.prefix hf (hx.toValid.retiming hc ho he),
      hf.old_model hr,hx.toValid.past_loss hw hr⟩

end PacketScale
end Damping.Clusters.Certified
