module

public import Unified.BridgeSolve
public import Unified.BridgeTests
public import Unified.PacketInverseFollows

@[expose] public section

/-! # A corrected solution with the same timing, transfers and stopping law -/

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


open Kirchhoff.Unified.Forecast (inClock)
open Kirchhoff.Unified.Forecast.Packet (leg)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "f₀" => cl.center M + cl.out M
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ f₀ (cl.trialWeight s.a d.R (μ/4) V₁ K)


open Kirchhoff.Unified.Select (transfers connectionPeriod)
open Kirchhoff.Unified.Stage.Bootstrap (EdgeDrift pureWeight)
open Kirchhoff.Weights.Old (Period)
variable {ψ : c.Tight μ z} {k : ℕ}
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₁ H₁ K u.Z
local notation "proposed₀" => d.proposal K M g.state
local notation "table₀" => transfers s.X (factors z) d.ω d.R M (middle S₁ H₁ e₀ M) T proposed₀
local notation "chosen₀" => Weights.Phase.schedule S₁ H₁ e₀ M k
local notation "last₀" => Fin.last M
local notation "w₀" => cl.trialWeight s.a d.R (μ/4) V₁ K
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 900000 in
theorem Prior.correct (h : d.Prior u B C e₀ T g) (hw : d.AtPlan u B C)
    (ha : u.PacketControl ψ C d.R)
    (hsel : Select.Selected route₀ S₁ H₁ e₀ K M T table₀ u.levels.η
      (reserve u.levels.η fees M) k)
    (hprot : Protected route₀ s.a d.R (μ/4) V₁ S₁ H₁ e₀ K M k T (table₀ k) u.levels.η fees
      u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z)
    (hnear : ∀ j ≤ k+1+minimum S₁ H₁ (M+1), ‖(proposed₀) k j - (β₁,E₁)‖ ≤ u.ξ)
    (ho : Weights.Phase.outgoing S₁ H₁ chosen₀ = cl.out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)
    (hp : Allowed S₁ H₁ (width K) cl.out)
    (hmodel : d.Model u M g.state)
    (hinit : cl.Initial s.a u.radii.B₁ box₀)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (hd : EdgeDrift (g.model cl) (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (g.model cl e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ cl.out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (hold : d.Held u cl hN hs (fun x : (box₀).box => x.val) stop e₀ T)
    (hal : ∀ t : (box₀).box, ∀ i ∈ Finset.Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) (d.forecast K M)
        (leg (d.forecast K M) P₀ Q₀ g.state (cl.out M) (i-cl.center M))
        ((sys).arc t.val (stop t) i) (activeAt M) ((sys).phaseTime t.val (stop t) i) (ε₀ i))
    (hshot : ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w (g.Y cl z) t.val.1 (cl.report ((sys).response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J))
    (heb : ∀ t : (box₀).box, (box₀).EnergyBounds
      (energyUpdate (box₀).E ((sys).cost t.val (stop t)) cl.N)) :
    ∃ y : PacketShot d c p (M+1), y.Solved u B C chosen₀ ∧ y.Follows u ∧
      StepClose s.a d.R (μ/4) V₁ S₁ H₁ chosen₀ K M (table₀ k) y.transfer u.Z := by
  have hS : cl.short = S₁ := congrArg Clock.short hcl
  have hH : cl.long = H₁ := congrArg Clock.long hcl
  have hall : Allowed cl.short cl.long (width K) cl.out := by
    rw [hS,hH]
    exact hp
  obtain ⟨_,hpre,hq,_⟩ := h.profiles hw hcl ho hsel.before
  have hin := PastData.inside hmodel hS hH hall hq
  obtain ⟨hclose,hband,hdata⟩ := h.tests (stop := stop) hw ha hsel hprot hnear ho hcl hp
    hmodel hop hd hshift hold
  obtain ⟨t,hx⟩ := h.solve (stop := stop) hw ha.rates ha.past hsel.bounded ho hsel.before
    hcl hmodel hinit hop hal hband hdata hshift hshot heb
  have hy := hw.solution_follows (hN := hN) (hs := hs) (stop := stop)
    ha.tight ha.source ha.past hsel.bounded ho hp hcl hpre hin τ hshift t hx
  exact ⟨_,hx,hy,hclose t⟩

end Damping.Clusters.Certified.PacketScale
