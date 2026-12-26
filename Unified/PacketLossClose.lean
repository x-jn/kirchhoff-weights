module

public import Unified.PacketLossUpdate
public import Unified.PacketLossPlan

@[expose] public section

/-!
# Closure of the energy coordinate in a packet box

Both losses come from the generated trajectory of the very same
trial. In the empty prefix the old-step premise has no instances.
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

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 650000 in
theorem trial_energy
    {k : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hw : d.AtPlan u B C) (hreq : u.Rates req) (hf : u.ForecastAt d.R)
    (h₁ : cl.short = s.trialS d.R) (h₂ : cl.long = s.trialH d.R)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (q : (sys₀).Trials (fun t : (box₀).box => t.val) k L c.H B C)
    (hm : d.Model u M g.state)
    (ho : ∀ t : (box₀).box, ∀ j < cl.center M,
      |g.loss j - (sys₀).cost t.val (k t) j| ≤
        Stage.radius s.a d.R V₀ cl.short cl.long cl.out j * (u.oldRate * W₀ j))
    (hh : ∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
        ((sys₀).error t.val (k t) j) ≤ W₀ j)
    (hal : ∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) b₀ (o₀ (j-cl.center M))
        ((sys₀).arc t.val (k t) j) (activeAt M)
        ((sys₀).phaseTime t.val (k t) j) (ε₀ j)) :
    ∀ t : (box₀).box,
      (box₀).EnergyBounds (energyUpdate (box₀).E ((sys₀).cost t.val (k t)) cl.N) := by
  refine bounds_of_charges (g := g) (cl := cl) (u := u) (F := PacketLoss.omitted K M)
    (loss := fun t => (sys₀).cost t.val (k t)) hw hreq h₁ h₂ hp (PacketLoss.omitted_ge K M) ho ?_
  intro t j hj
  exact charge_at (g := g) (cl := cl) (k := k) (hN := hN) (θ := θ) (hs := hs) (u := u)
    hw hreq hf h₁ h₂ hp q hm t hj (hh t j hj) (hal t j hj)

end Damping.Clusters.Certified.PacketScale.PastData
