module

public import Unified.PacketInverseSolved
public import Unified.PacketInverseRetained
public import Unified.PacketInverseAligned

@[expose] public section

/-!
# One extension of a signed packet shot from the two physical comparisons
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


open Kirchhoff.Unified.Forecast (inClock)
open Kirchhoff.Unified.Forecast.Packet (leg)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "f₀" => cl.center M + cl.out M
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ f₀ (cl.trialWeight s.a d.R (μ/4) V₁ K)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem AtPlan.extend (hw : d.AtPlan u B C)
    (hrate : u.Rates req) (hpast : u.Past C d.R)
    (hx : x.Solved u B C e₀) (hf : x.Follows u)
    (he : ∀ j, e j ≤ width K) (ho : Weights.Phase.outgoing S₁ H₁ e = cl.out)
    (he' : ∀ j < M, e j = e₀ j)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)

    (hmodel : d.Model u M (g₀).state)
    (hinit : cl.Initial s.a u.radii.B₁ box₀)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (hal : ∀ t : (box₀).box, ∀ i ∈ Finset.Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) (d.forecast K M)
        (leg (d.forecast K M) P₀ Q₀ (g₀).state (cl.out M) (i-cl.center M))
        ((sys).arc t.val (stop t) i) (activeAt M) ((sys).phaseTime t.val (stop t) i) (ε₀ i))
    (hband : ∀ t : (box₀).box, PreparedBands route₀ S₁ H₁ e K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) u.q.B u.q.c u.θ μ)
    (ht : ∀ t : (box₀).box, Passive.PacketData u.q (μ/4) μ S₁ H₁ e K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) ((sys).phaseTime t.val (stop t)) route₀)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist ((g₀).model cl e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ cl.out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (hshot : ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w ((g₀).Y cl z) t.val.1 (cl.report ((sys).response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J))
    (heb : ∀ t : (box₀).box, (box₀).EnergyBounds
      (energyUpdate (box₀).E ((sys).cost t.val (stop t)) cl.N)) :
    ∃ t : (box₀).box, (d.solution c hcl hN hs τ box₀ stop t z).Solved u B C e := by
  have hp : Allowed S₁ H₁ (width K) cl.out := by
    rw [← ho]
    exact Weights.Phase.common_allowed _ _ he
  have hS : cl.short = S₁ := congrArg Clock.short hcl
  have hH : cl.long = H₁ := congrArg Clock.long hcl
  have hallowed : Allowed cl.short cl.long (width K) cl.out := by rw [hS,hH]; exact hp
  have hr := hx.toValid.retained hcl ho he'
  have hpre := hx.prefix hf (hx.toValid.retiming hcl ho he')
  have hin := PastData.inside (g := g₀) hmodel hS hH hallowed (hf.old_model hr)
  exact hw.solve (hN := hN) (hs := hs) (stop := stop) he ho hp hcl hpre hin hinit
    hop.trials hop.stops hop.speed hop.centers hop.margin hband ht
    (hw.previous (stop := stop) hrate hpast hx he ho he' hcl hop)
    (hw.added (g := g₀) (stop := stop) hp hcl hmodel hop hal) hshift hshot heb

end Damping.Clusters.Certified.PacketScale
