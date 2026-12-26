module

public import Unified.PacketLossEnergy
public import Damping.SpectralPacketSplice
public import Damping.SpectralPacketRates

@[expose] public section

/-!
# The energy part of the finite map

The prefix and the appended forecasts are evaluated at the same
trial. Tolerances for the old coefficient and for the weight-dependent
part of the new comparison are absorbed in the secondary constant.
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
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ (f₀) W₀
local notation "o₀" => leg b₀ P₀ Q₀ g.state (cl.out M)


set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 550000 in
theorem bounds_of_charges {F : Finset ℕ}
    {loss : (box₀).box → ℕ → ℝ}
    (hw : d.AtPlan u B C) (hreq : u.Rates req)
    (h₁ : cl.short = s.trialS d.R) (h₂ : cl.long = s.trialH d.R)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (hF : ∀ i ∈ F, M/4 ≤ i+K+2)
    (ho : ∀ t : (box₀).box, ∀ j < cl.center M,
      |g.loss j - loss t j| ≤
        Stage.radius s.a d.R V₀ cl.short cl.long cl.out j * (u.oldRate * W₀ j))
    (hn : ∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      |loss t j - g.cost cl j| ≤
        u.κ.multiplier * Waits.err V₀ d.R s.a (M/4) * ε₀ j +
          passiveTail s.a d.R (μ/4) u.κ.recent cl.short (M/4) F) :
    ∀ t : (box₀).box,
      (box₀).EnergyBounds (energyUpdate (box₀).E (loss t) cl.N) := by
  have hr : EnergyReady s.a d.R (μ/4) V₀ cl.short cl.long K (width K)
      (u.κ.secondary u.j s.a μ) u.κ.recent := by
    rw [h₁,h₂]
    exact hw.hw.energy
  have hD : u.κ.multiplier * u.j.D ≤ u.κ.secondary u.j s.a μ := le_max_right ..
  have hleft (t : (box₀).box) (j : ℕ) (hj : j < cl.center M) :
      |g.cost cl j - loss t j| ≤
        Stage.radius s.a d.R V₀ cl.short cl.long cl.out j * (u.oldRate * W₀ j) := by
    rw [g.cost_old cl j hj]
    exact ho t j hj
  intro t
  have hcmp := PacketLoss.combine (κ := u.κ) (M := M) (out := cl.out)
    (N := cl.N) (f := f₀) (μ := μ) (F := F) (m := g.cost cl) (ℓ := loss t)
    hr.toReady hD hreq.loss (hleft t) (hn t)
  refine ⟨?_, energyUpdate_zero ..⟩
  intro i
  rw [Real.norm_eq_abs]
  exact hr.bound (M := M) (N := cl.N) (p := cl.out) (s := i.val)
    (loss := loss t) (model := g.cost cl)
    hp (cl.strict.monotone (Nat.le_succ M)) le_rfl hF
    u.κ.leading_nonneg u.band.positive hcmp E₁ (Nat.le_of_lt_succ i.isLt)

end Damping.Clusters.Certified.PacketScale.PastData
