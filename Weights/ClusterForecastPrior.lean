module

public import Weights.ClusterForecastPlan
public import Weights.ClusterForecastOrigins
public import Unified.BridgeHold

@[expose] public section

/-!
# Initial data for the new comparison from the solved prefix

In the first box the set of retained labels is empty. In each later
box the same old packet supplies the initial value and the history
of each retained frequency, with the prescribed time units.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Cluster (newCompact newGain)
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width outgoing common_allowed)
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

open Kirchhoff.Unified.Forecast.Packet (Origins)
open Kirchhoff.Weights.Cluster (boxFactor)
local notation "ρ₀" => timeUnit s.a d.R cl.short cl.long cl.out
variable {e f : ℕ → ℕ} {T : Label → ℕ → Directions.Op}

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem Prior.new_origins
    (h : d.Prior u B C e T g) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hc : cl = cl₀)
    (ho : outgoing (s.trialS d.R) (s.trialH d.R) f = out) (he : ∀ j < M, f j = e j)
    (hf : ∀ j, f j ≤ width K)
    (ha : d.Opened u B C cl box₀ hN hs τ k) :
    g.Aligned cl ∧ ∀ t : (box₀).box, Origins b₀ g.state (support (M+1)) u.flightSize C u.oldRate ρ₀ W₀ (cl.center M)
      ((sys₀).seedAt t.val (k t)) ((sys₀).phaseTime t.val (k t)) ((sys₀).phaseField t.val (k t)) := by
  cases h with
  | zero =>
    refine ⟨PastData.empty_aligned cl,?_⟩
    intro t
    rw [cl.center_zero]
    refine Origins.empty (b := d.forecast K 0) ?_ _ _ _ _ _ _ _ _ _ _
    change Forecast.oldLabels K 0 = ∅
    simp
  | @step M e x hx _ _ _ _ =>
    have h₀ := hx.toValid
    have hr := h₀.retained hc ho he
    have hhist := (h₀.splice hw hp hc ho he hf ha).1
    have hcen : x.cl.N = cl.center (M+1) := hr.center le_rfl
    refine ⟨h₀.aligned hr,?_⟩
    intro t
    exact Origins.extend (a := s.a) (R := d.R) (α := μ/4) (U := V₀)
      (K := K) (M := M+1) (b := d.forecast K (M+1))
      (c := cl) (c₀ := x.cl) (g := d.system c cl hN (fun _ => 1) hs) (g₀ := x.g)
      (z₀ := fun t : x.box.box => t.val) (k₀ := x.stop)
      (z := t.val) (k := k t) (ρ := timeUnit s.a d.R cl.short cl.long cl.out)
      h₀.trials x.t h₀.agreement (hhist t)
      (fun _ h' => (mem_sdiff.mp (Forecast.old_passive K (M+1) h')).1)
      hcen u.flight_time u.flight_cap (fun i hi => hr.unit _ _ (hi.trans_eq hcen.symm))
      (x.cl.energyAt x.path x.cl.N)

end Damping.Clusters.Certified.PacketScale
