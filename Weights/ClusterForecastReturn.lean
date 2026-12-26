module

public import Weights.ClusterForecastControl
public import Weights.ClusterForecastAlignment
public import Unified.PacketForecastPeriodicPlan
public import Weights.ClusterPhysical
public import Weights.PhaseShotsSigned

@[expose] public section

/-!
# The actual return segment on the new edge

The forecast and the controller use the same pair of marks, including
the same signed factor at each endpoint.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale.PastData

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Cluster (newCompact newGain)
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (timeUnit)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (inClock)
open Kirchhoff.Unified.Forecast.Packet (leg newMass)
open Finset MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {req : PacketDemand}
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}
    {g : PastData d K M} {cl : Clock Bool p (M+1)}
    {hN : 0 < cl.N}
    {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {L : ℕ → support (M+1) → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "f₀" => cl.center M + cl.out M
local notation "V₀" => s.trialU d.R
local notation "b₀" => d.forecast K M
local notation "W₀" => cl.trialWeight s.a d.R (μ/4) V₀ K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₀ K
  (g.Y cl z) (g.Z cl) (g.E cl)
local notation "sys₀" => d.system c cl hN (fun _ => 1) hs
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ (f₀) W₀
local notation "o₀" => leg b₀ P₀ Q₀ g.state (cl.out M)

variable {out : ℕ → ℕ} {τ : ℕ → ℝ}
    {k : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K
      (g.Y cl z) (g.Z cl) (g.E cl)).box → ℕ → d.fibers (support (M+1)) → ℝ}

local notation "cl₀" => signedClock s.P p (M+1) (s.trialS d.R) (s.trialH d.R) out
local notation "e₀" => Fin.last M

local notation "ref₀" => (fun e => signedValue (factors z) s.X s.frame (cl.m.kind e))

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem clock_periodic
    (hw : d.AtPlan u B C) (hc : cl = cl₀)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (hτ : cl.Centers s.P (factors z) s.frame τ)
    (hm : d.Model u M g.state)
    {j : ℕ} (hj : j ∈ Ico (cl.center M) cl.N)
    (ht : Arcs.Gate c.T (τ j) c.d 1 c.v)
    (hgap : Loss.modelGap μ f₀ j < u.η) :
    Nonempty (cl.PacketPeriodic (g.params cl (j-cl.center M)) (o₀ (j-cl.center M))
      ref₀ s.a d.R μ c.H c.T c.m c.v c.d s.J d.ω (fun _ => 1) τ f₀ j) := by
  subst cl
  exact hw.hw.packet_periodic hw.hω hp hτ hm hj ht hgap

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem predicted_return
    (hw : d.AtPlan u B C) (hc : cl = cl₀)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (ha : d.Opened u B C cl box₀ hN hs τ k)
    (hm : d.Model u M g.state) (hcl : u.Clear d.R) (hn : u.PacketNew C d.R)
    (hg : g.Aligned cl)
    (hU : newCompact c.H c.T b.Z ≤ u.κ.U)
    (hC : newGain c.H c.T c.m c.v s.A ≤ u.C) (hT : c.T ≤ u.κ.T)
    (t : (box₀).box) {j : ℕ} (hj : j ∈ Ico (cl.center M) cl.N)
    (hh : newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
      ((sys₀).error t.val (k t) j) ≤ W₀ j) :
    PacketLoss.Alignment (I := support (M+1)) b₀ (o₀ (j-cl.center M))
      ((sys₀).arc t.val (k t) j) (activeAt M)
      ((sys₀).phaseTime t.val (k t) j) (ε₀ j) := by
  have h₁ : cl.short = s.trialS d.R := congrArg Clock.short hc
  have h₂ : cl.long = s.trialH d.R := congrArg Clock.long hc
  have ht := hn.schedule h₁ h₂
  have hx : Forecast.EdgeBox s.a d.R β₁ s.A s.L c.H V₀ cl.short cl.long d.ω γ M := by
    rw [h₁,h₂]
    exact hw.edgeBox M
  have hm' : Forecast.Packet.Model s.a d.R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ
      V₀ cl.short cl.long K (width K) M b₀ (Metric.closedBall (β₁,E₁) s.δ)
      (d.forecastOrbit M) (d.forecastOrbit (M+1)) g.state := by
    rw [h₁,h₂]
    exact hm
  have hH : 2 ≤ c.H := by linarith only [c.limits.lower]
  have hρ : (sys₀).ρ j = (Waits.freq d.R s.a (M/4))⁻¹ := by
    change timeUnit s.a d.R cl.short cl.long cl.out j = _
    rw [timeUnit,Waits.nodeGen_of_edge cl.short cl.long cl.out (m := M)
      (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
  have hreg := hm'.regular (mem_Icc.mpr (hp M))
    (Clock.PacketSystem.Trials.forecast_count (c := cl) (mem_Ico.mp hj).2.le)
  have hperiod := clock_periodic (g := g) hw hc hp ha.centers hm hj
    (ha.trials.hit ha.stops t (mem_Ico.mp hj).2).toGate
  obtain ⟨i,i',hi,rfl⟩ := Weights.Phase.signed_locate (c := cl) (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  have hq := predicted_reading (g := g) ha hm hcl hn hg h₁ h₂ hp t i hh
  rw [g.model_last] at hq
  exact ha.trials.marked_phase (b := b₀) (c := cl) (g := sys₀) (D := d.points) (r := d.radius)
    (a := s.a) (R := d.R) (α := μ/4) (μ := μ) (U := V₀) (K := K) (M := M)
    (κ := u.κ) (u := u.j) (Y := g.Y cl z) (Z := g.Z cl) (T := g.E cl)
    (E := E₁) (J := u.q.J) (φ := ref₀) (γ := γ)
    ha.stops t hi hperiod hreg ht.exponent ht.ready hx u.band.positive c.floor hH
    u.primary u.secondary.rate hC hU hT u.secondary.chart.symm rfl hρ
    (cl.marked_parameters d.F beta_pos beta_one c.time.le d.inside hN (fun _ => 1) hs e₀ i i' hi)
    (fun _ => rfl) (fun _ => rfl) (ht.slope _) (g.Y_last cl z i) hq

end Damping.Clusters.Certified.PacketScale.PastData
