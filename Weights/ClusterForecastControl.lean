module

public import Weights.ClusterForecastPlan
public import Weights.ClusterForecastModel
public import Unified.BridgeScale
public import Damping.SpectralPacketAnchors

@[expose] public section

/-!
# Reading the new edge in a box of genuine spectral trajectories

The terminal energy is controlled by the same closed box. In particular
the comparison of the last reading does not ask for an extra crossing.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale.PastData

open Kirchhoff Kirchhoff.Cascade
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

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem predicted_reading
    (ha : d.Opened u B C cl box₀ hN hs τ k) (hm : d.Model u M g.state)
    (hcl : u.Clear d.R) (hn : u.PacketNew C d.R) (hg : g.Aligned cl)
    (h₁ : cl.short = s.trialS d.R) (h₂ : cl.long = s.trialH d.R)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (t : (box₀).box) (i : cl.Time e₀)
    (hh : newMass b₀ (support (M+1)) (g.path cl (cl.stamp e₀ i-cl.center M))
      ((sys₀).error t.val (k t) (cl.stamp e₀ i)) ≤ W₀ (cl.stamp e₀ i)) :
    dist (g.model cl e₀ i) ((sys₀).sourceParams t.val (k t) e₀ i) ≤
      W₀ (cl.stamp e₀ i) * (Stage.energyCap s.a u.κ.leading μ+1) := by
  have ht := hn.schedule h₁ h₂
  have hms : Forecast.Packet.Model s.a d.R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ
      V₀ cl.short cl.long K (width K) M b₀ (Metric.closedBall (β₁,E₁) s.δ)
      (d.forecastOrbit M) (d.forecastOrbit (M+1)) g.state := by
    rw [h₁,h₂]
    exact hm
  rw [g.model_last]
  refine Clock.PacketSystem.Trials.predicted_shift (σ := Bool) (p := p) (M := M) (K := K)
    (c := cl) (D := d.points) (r := d.radius) (b := b₀) (g := sys₀)
    (H := c.H) (B := B) (C := C) (J := u.q.J) (a := s.a) (R := d.R)
    (α := μ/4) (μ := μ) (E := E₁) (A := u.κ.leading) (U := V₀)
    (Y := g.Y cl z) (Z := g.Z cl) (T := g.E cl)
    (β := β₁) (B₀ := s.A) (D₀ := b.Z) (Z₀ := b.N*b.N) (η := u.ξ)
    (Q := Metric.closedBall (β₁,E₁) s.δ) (P := d.forecastOrbit M)
    (P' := d.forecastOrbit (M+1)) (W := width K) (s := g.state) (κ := k)
    ha.trials t i ht.ready ht.exponent ht.allowance
    (fun _ => rfl) rfl hms (mem_Icc.mpr (hp M)) (ht.tube (support (M+1))) (Clock.energy_ceiling (b := box₀) ha.ceiling t _)
    ?_ (g.Z_new cl) (g.E_new cl hg.balance) (ht.gain (support (M+1))) hh
  exact (hcl (M+1)).energy.trans ((by nlinarith only [sq_nonneg s.d] : s.d^2/4 ≤ s.d^2/2).trans
    (ha.margin t _ (cl.stamp_le e₀ i)))

end Damping.Clusters.Certified.PacketScale.PastData
