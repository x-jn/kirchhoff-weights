module

public import Weights.ClusterForecastPrior
public import Weights.ClusterForecastMass

@[expose] public section

/-!
# The last edge of an opened box

One common forecast controls the weighted packet error, the coordinates
read by the implicit chart, and the stopped motion used in the loss.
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

variable {e f : ℕ → ℕ} {T : Label → ℕ → Directions.Op}

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem Prior.new_edge
    (h : d.Prior u B C e T g) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hc : cl = cl₀)
    (ho : outgoing (s.trialS d.R) (s.trialH d.R) f = out) (he : ∀ j < M, f j = e j)
    (hf : ∀ j, f j ≤ width K)
    (ha : d.Opened u B C cl box₀ hN hs τ k)
    (hm : d.Model u M g.state) (hcl : u.Clear d.R) (hn : u.PacketNew C d.R)
    (hU : newCompact c.H c.T b.Z ≤ u.κ.U)
    (hC : newGain c.H c.T c.m c.v s.A ≤ u.C) (hT : c.T ≤ u.κ.T) :
    (∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
        ((sys₀).error t.val (k t) j) ≤ W₀ j) ∧
    (∀ t : (box₀).box, ∀ i : cl.Time e₀,
      dist (g.model cl e₀ i) ((sys₀).sourceParams t.val (k t) e₀ i) ≤
        W₀ (cl.stamp e₀ i) * (Stage.energyCap s.a u.κ.leading μ+1)) ∧
    ∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) b₀ (o₀ (j-cl.center M))
        ((sys₀).arc t.val (k t) j) (activeAt M)
        ((sys₀).phaseTime t.val (k t) j) (ε₀ j) := by
  have hallowed : Allowed cl.short cl.long (width K) cl.out := by
    rw [show cl.short = s.trialS d.R from congrArg Clock.short hc,
      show cl.long = s.trialH d.R from congrArg Clock.long hc,
      show cl.out = out from congrArg Clock.out hc,← ho]
    exact common_allowed _ _ hf
  obtain ⟨hg,hs₀⟩ := h.new_origins hw hp hc ho he hf ha
  exact PastData.predicted_edge (g := g) (cl := cl) (k := k)
    hw hc hallowed ha hm hcl hn hg hU hC hT hs₀

end Damping.Clusters.Certified.PacketScale
