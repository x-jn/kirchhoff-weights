module

public import Unified.BridgeLaunch
public import Unified.PacketArcStage
public import Unified.PacketArcAppended
public import Unified.PacketArcBase

@[expose] public section

/-! # Active estimates for the signed packet correction -/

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
    {cl : Clock Bool p (M+1)} {g : PastData d K M} {T : Label → ℕ → Directions.Op} {e₀ : ℕ → ℕ} {req : PacketDemand}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁

local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (PastData.Y g cl z) (PastData.Z g cl) (PastData.E g cl)
local notation "sys" => d.system c cl hN (fun _ => 1) hs



set_option warningAsError true
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Prior.active_shots (h : d.Prior u B C e₀ T g) (hw : d.AtPlan u B C)
    (hrate : u.Rates req) (hpast : u.Past C d.R)
    (harcs : ArcScale s.a d.R (μ/4) s.A c.H c.T u.ψ S₁)
    (hen : u.EnergyAt d.R)
    (he : ∀ j, e j ≤ width K) (ho : Weights.Phase.outgoing S₁ H₁ e = cl.out)
    (he' : ∀ j < M, e j = e₀ j)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)

    (hmodel : d.Model u M g.state)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (hd : Bootstrap.EdgeDrift (g.model cl)
      (Bootstrap.pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (g.model cl e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ cl.out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    : ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w (g.Y cl z) t.val.1 (cl.report ((sys).response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J) := by
  have hS : cl.short = S₁ := congrArg Clock.short hcl
  have hH : cl.long = H₁ := congrArg Clock.long hcl
  have hp : Allowed S₁ H₁ (width K) cl.out := by
    rw [← ho]
    exact Weights.Phase.common_allowed _ _ he
  have hall : Allowed cl.short cl.long (width K) cl.out := by
    rw [hS,hH]
    exact hp
  obtain ⟨_,hpre,hq,hcost⟩ := h.profiles hw hcl ho he'
  have hin := PastData.inside hmodel hS hH hall hq
  have hE := PastData.energy_near hmodel hw hS hH hall hen hcost
  have hX := hw.fixed_active hp hcl hpre hin
  have hY := hw.active (Z := g.Z cl) (E₀ := g.E cl) hp hcl hpre hin
  refine hw.active_rows (hN := hN) (hs := hs) (stop := stop) (Z := g.Z cl) (E₀ := g.E cl)
    hrate hpast hp hcl hpre hin hd hop hshift ?_
  cases h with
  | zero =>
    intro t l hl
    exact (Nat.not_lt_zero _ hl).elim
  | step hx _ _ _ _ =>
    exact hw.old_rows (hN := hN) (hs := hs) (stop := stop) hpast hrate harcs hx hcl ho he'
      he hop hE hX hY

end Damping.Clusters.Certified.PacketScale
