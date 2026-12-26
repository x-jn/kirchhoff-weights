module

public import Unified.PacketInverseAppended
public import Unified.BridgeScale
public import Unified.PacketFutureScale
public import Weights.ClusterForecastNear
public import Damping.SpectralPacketSplice

@[expose] public section

/-!
# The added passive interval from the physical alignment estimate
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
    {cl : Clock Bool p (M+1)} {g : d.PastData K M}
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
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (g.Y cl z) (g.Z cl) (g.E cl)
local notation "sys" => d.system c cl hN (fun _ => 1) hs

open Kirchhoff.Unified.Forecast (inClock)
open Kirchhoff.Unified.Forecast.Packet (leg)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "f₀" => cl.center M + cl.out M
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ f₀ (cl.trialWeight s.a d.R (μ/4) V₁ K)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem AtPlan.added (hw : d.AtPlan u B C)
    (hp : Allowed S₁ H₁ (width K) cl.out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)
    (hm : d.Model u M g.state)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (ho : d.Opened u B C cl box₀ hN hs τ stop)
    (hal : ∀ t : (box₀).box, ∀ i ∈ Finset.Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) (d.forecast K M)
        (leg (d.forecast K M) P₀ Q₀ g.state (cl.out M) (i-cl.center M))
        ((sys).arc t.val (stop t) i) (activeAt M) ((sys).phaseTime t.val (stop t) i) (ε₀ i))
    (t : (box₀).box) (i : cl.Slot) (hi : i.future = true)
    (hsize : (cl.slotLabel i).1+K+3 ≤ M/4) :
    Passive.NewComparison u.q s.a d.R (μ/4) μ V₁ S₁ H₁ cl.out K M (cl.slotLabel i).1 cl.N
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t) (cl.slotLabel i))
      ((sys).exponent t.val (stop t) i) (i.model (g.Z cl i)) := by
  refine hw.hw.packet_appended (flight := f₀) (Z := g.Z cl) (cl := cl)
    («sys» := sys) (stop := stop) (σ₀ := d.points) (r₀ := d.radius)
    (h := d.forecast K M) (y := g.state) (P := d.forecastOrbit M) (Q := d.forecastOrbit (M+1))
    hw.hω hp hcl ho.trials le_rfl
    (fun t => d.centre c hN (fun _ => 1) hs t.val (stop t))
    (d.forecast_frame K M) hm (fun l _ _ j hj => g.Z_new cl l j hj) ?_ t i hi hsize
  intro y j hj
  rw [u.secondary.constant,u.secondary.weight]
  exact field_alignment (g := sys) (D := d.points) (r := d.radius) (b := d.forecast K M)
    (z := y.val) (k := stop y) (i := j) (A := activeAt M) (E := ε₀ j)
    (o := leg (d.forecast K M) P₀ Q₀ g.state (cl.out M) (j-cl.center M)) rfl (hal y j hj)

end Damping.Clusters.Certified.PacketScale
