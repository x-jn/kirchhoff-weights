module

public import Unified.PacketInverseHistory
public import Unified.BridgeScale
public import Damping.SpectralOldShot
public import Damping.SpectralPacketPrefix

@[expose] public section

/-!
# Time and field comparison on the interval of the preceding packet solution
-/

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
    {cl : Clock Bool p (M+1)} {x : PacketShot d c p M} {e₀ : ℕ → ℕ} {req : PacketDemand}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "g₀" => x.pastData K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (PastData.Y g₀ cl z) (PastData.Z g₀ cl) (PastData.E g₀ cl)
local notation "sys" => d.system c cl hN (fun _ => 1) hs


set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem AtPlan.previous (hw : d.AtPlan u B C)
    (hrate : u.Rates req) (hpast : u.Past C d.R)
    (hx : x.Solved u B C e₀)
    (he : ∀ j, e j ≤ width K) (ho : Weights.Phase.outgoing S₁ H₁ e = cl.out)
    (he' : ∀ j < M, e j = e₀ j)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (t : (box₀).box) :
    PassivePrefix cl u.q s.a d.R (μ/4) μ V₁ e K route₀ F₁ G₁ ((g₀).Y cl z) ((g₀).Z cl)
      ((sys).phaseTrace β₁ γ d.ω t.val (stop t)) ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) ∧
    PrefixLines cl u.q s.a d.R (μ/4) μ V₁ e K route₀ u.θ F₁ G₁ ((g₀).Y cl z)
      (evaluate (signedTable cl.m b₁ s.X s.frame) ((g₀).model cl))
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) := by
  have hr := hx.toValid.retained hcl ho he'
  have hal := hx.toValid.aligned hr
  have hh := hx.toValid.history (hN := hN) (hs := hs) (κ := stop)
    hw hpast hcl ho he' he hop.centers ((g₀).Y_old cl z)
    ((g₀).Z_old cl) (hx.toValid.E_history hr) hop.trials hop.stops
  exact hx.packet_prefixes (hN := hN) (hs := hs) (κ := stop)
    (model := (g₀).model cl) hw hrate hcl ho he'
    ((g₀).Y_old cl z) hal.Z_retained (fun j => (g₀).model_old cl j.castSucc j.isLt)
    hop.trials hh t

end Damping.Clusters.Certified.PacketScale
