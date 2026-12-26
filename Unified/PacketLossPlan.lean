module

public import Unified.PacketLossActual
public import Damping.SpectralPacketSplice
public import Damping.SpectralPacketRates

@[expose] public section

/-!
# A bound at every appended step in the allocated trial

The parameters and the time limits in the two charges may differ.
The clocks and the measures are identified before comparing them.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale.PastData

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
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
    {hN : 0 < cl.N} {θ : ℕ → ℝ}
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
local notation "sys₀" => d.system c cl hN θ hs
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ (f₀) W₀
local notation "o₀" => leg b₀ P₀ Q₀ g.state (cl.out M)

private theorem forecast_le {x y v w : ℝ} (h : x = y) (h' : |v - y| ≤ w) :
    |v - x| ≤ w := h.symm ▸ h'

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 620000 in
theorem charge_at
    {k : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hw : d.AtPlan u B C) (hreq : u.Rates req) (hf : u.ForecastAt d.R)
    (h₁ : cl.short = s.trialS d.R) (h₂ : cl.long = s.trialH d.R)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (q : (sys₀).Trials (fun t : (box₀).box => t.val) k L c.H B C)
    (hm : d.Model u M g.state)
    (t : (box₀).box) {j : ℕ} (hj : j ∈ Ico (cl.center M) cl.N)
    (hh : newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
      ((sys₀).error t.val (k t) j) ≤ W₀ j)
    (hal : PacketLoss.Alignment (I := support (M+1)) b₀ (o₀ (j-cl.center M))
      ((sys₀).arc t.val (k t) j) (activeAt M)
      ((sys₀).phaseTime t.val (k t) j) (ε₀ j)) :
    |(sys₀).cost t.val (k t) j - g.cost cl j| ≤
      u.κ.multiplier * Waits.err V₀ d.R s.a (M/4) * ε₀ j +
        passiveTail s.a d.R (μ/4) u.κ.recent cl.short (M/4) (PacketLoss.omitted K M) := by
  have hm' : Forecast.Packet.Model s.a d.R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ V₀
      cl.short cl.long K (width K) M b₀ (Metric.closedBall (β₁,E₁) s.δ)
      (d.forecastOrbit M) (d.forecastOrbit (M+1)) g.state := by
    rw [h₁,h₂]
    exact hm
  have hx : Forecast.EdgeBox s.a d.R β₁ s.A s.L c.H V₀ cl.short cl.long d.ω γ M := by
    rw [h₁,h₂]
    exact hw.edgeBox M
  have hα : μ/4 ≤ d.R := by linarith only [hf.reserve, u.band.positive]
  have hR : 2 ≤ d.R := by linarith only [hf.conditions.lower,hx.dual]
  have hr : Ready s.a d.R (μ/4) V₀ cl.short cl.long K := by
    rw [h₁,h₂]; exact hw.budget.ready
  have hc : Loss.Moments s.a d.R (μ/4) u.j.L cl.short := by
    rw [h₁]; exact hw.hw.moments
  have hρ : (b₀).ρ = (sys₀).ρ j := by
    change (Waits.freq d.R s.a (M/4))⁻¹ = timeUnit s.a d.R cl.short cl.long cl.out j
    rw [timeUnit,Waits.nodeGen_of_edge cl.short cl.long cl.out (m := M)
      (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
  have henv : W₀ j ≤ ε₀ j :=
    (u.primary.leading.bound (q := u.j) (f := f₀) (j := j) (w := W₀) hr.apos u.band.positive
      (hr.weight_pos ..).le u.secondary.rate).2.2.1
  apply forecast_le (g.cost_new cl j (mem_Ico.mp hj).1)
  obtain ⟨hP,hQ⟩ := hw.forecast_marks M
  exact PacketLoss.charge (b := b₀) (g := sys₀) (k := k) (κ := u.κ)
    (a := s.a) (R := d.R) (α := μ/4) (μ := μ) (E := E₁) (U := V₀) (K := K) (M := M)
    (σ := d.points) (v := g.state) (P := d.forecastOrbit M) (P' := d.forecastOrbit (M+1))
    (Y := g.Y cl z) (Z₀ := g.Z cl) (T := g.E cl) (c := cl)
    (A := u.κ.leading) (J := u.q.J) (δ := ε₀ j) (s := j)
    (B₀ := req.size c) (D := b.Z) (X := b.N) (G := b.N) q t hj (d.forecast_frame K M)
    hx hr hα hR hc hm' (mem_Icc.mpr (hp M)) hP hQ rfl hρ b.ceiling b.time
    (req.bound c) (req.freq c) hreq.bounds u.primary.amplitude (g.Z_new cl) hh henv hal

end Damping.Clusters.Certified.PacketScale.PastData
