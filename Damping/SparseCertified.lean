module

public import Damping.SparseSteps
public import Damping.SparseSystem
public import Unified.TrialPlan
public import Unified.TrialTarget
public import Unified.ForecastSigned

@[expose] public section

/-!
# Certified transfer trials for the physical extension

The old, solved array and the proposed new edge are compared with every
unsolved orbit on the active box. The output keeps a common witness
for the old measurements, the signed-band products and the endpoint
readings that enter the coupled solve.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter Orbit)
open Kirchhoff.Unified.Select (candidateStart transfers readings)
open Kirchhoff.Unified.Stage.Bootstrap (EdgeDrift pureWeight)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M k : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {A₁ A₂ : Parameter → Orbit Label} {v₀ : Forecast.State Label}
    {W₁ : Label → ℕ → Directions.Pair} {loss : ℕ → ℝ}
    {U₀ : Label → ℕ → Directions.Op} {D' : ℕ → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "δ₁" => dragOf β₁ ω γ
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out
local notation "ref₁" => signedTable (Restore.Clock.m cl₀) b₁ s.X s.frame
local notation "basis₁" => localFreq s.a 1 (18/5) b₁
local notation "route₀" => itinerary s.P b₁
local notation "updated" => Kirchhoff.Weights.Phase.schedule S₀ H₁ e M k
local notation "fees" => u.levels.charges s.a R (μ/4) V₁ S₀ H₁ K u.Z
local notation "prop₀" => transfers s.X b₁ ω R M (middle S₀ H₁ e M) U₀
  (readings s.a R β₁ ω γ K M A₁ A₂ v₀)
local notation "samples₀" => Forecast.Start.samples cl₀
  (candidateStart s.a R β₁ ω γ K M A₁ A₂ v₀) W₁ E₁ loss
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true

variable {Y : (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) out).State}
    {Z : (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) out).SideValues}
    {E₀ : Energy (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) out).N}

local notation "box₁" => Restore.Clock.trial cl₀ s.a R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y Z E₀

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Plan.AtScale.readings (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hm₀ : Forecast.Model s.a R (μ/4) β₁ E₁ b.Z (b.N*b.N) u.ξ V₁ S₀ H₁ ω γ K
      (width K) M (closedBall (β₁,E₁) s.δ) A₁ A₂ v₀)
    (hs : Select.Selected route₀ S₀ H₁ e K M U₀ prop₀ u.levels.η
      (reserve u.levels.η fees M) k)
    (hprot : Protected route₀ s.a R (μ/4) V₁ S₀ H₁ e K M k U₀ (prop₀ k) u.levels.η fees
      u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z)
    (hp : Allowed S₀ H₁ (width K) out)
    (he : Weights.Phase.outgoing S₀ H₁ updated = out)
    (hmodel : (cl₀).BoxModel s.a R (μ/4) β₁ u.radii.B₁ u.D V₁ K box₁ samples₀ ref₁
      (closedBall (β₁,E₁) (u.ν/2)))
    (hdrift : EdgeDrift (Restore.Clock.forecast (c := cl₀) β₁ samples₀)
      (pureWeight (cl₀).m s.a R V₁ S₀ H₁ out) b.drift)
    (hτ : (cl₀).Centers s.P b₁ s.frame τ)
    {runs : (box₁).box → Run}
    (hy : (cl₀).Paired s.a R β₁ c.H E₁ ω δ₁ basis₁ V₁ 1 (fun _ => c.T)
      τ (fun _ => c.d) (fun _ => c.v) (fun t : (box₁).box => t.val) runs)
    (hE : ∀ j, (box₁).E₀ j + (box₁).energyRad j ≤ c.H)
    (hm : ∀ t : (box₁).box, ∀ j ≤ (cl₀).N, s.δ^2/2 ≤ (cl₀).margin β₁ t.val j)
    (hold : ∀ t, Bootstrap.OldTransfers s.a R (μ/4) β₁ u.j.L u.j.J (u.κ.radius s.a μ)
      V₁ S₀ H₁ updated K M ω (fun i => γ (ω i)) (runs t).D D' U₀
      ((cl₀).reduced s.a R β₁ ω δ₁ (runs t))) :
    ∃ w : ∀ t, Passive.PreparedTrial u.q s.a R (μ/4) μ V₁ S₀ H₁ updated K (width K) (M+1)
        (Sparse.runTrace cl₀ β₁ ω γ (runs t)) ((cl₀).reduced s.a R β₁ ω δ₁ (runs t)) route₀,
      ∀ t, StepClose s.a R (μ/4) V₁ S₀ H₁ updated K M (prop₀ k)
          ((cl₀).reduced s.a R β₁ ω δ₁ (runs t)) u.Z ∧
        (w t).t = u.θ ∧ (w t).B = max s.A s.L ∧
        ∀ l : (cl₀).Slot, (cl₀).Reading updated K ((cl₀).reduced s.a R β₁ ω δ₁ (runs t))
          route₀ l (l.product ((cl₀).bandsAt s.a R β₁ ω δ₁ updated K (runs t))) (l.vector F₁ G₁) := by
  have hf := hw.frequencies ω hω
  have hc := c.calibrated
  have ho := fun i => (hω i).trans hc.one
  have hguide := b.guide u.band.chosen u.r u.reference
  have hdata := hw.data.data
  have h0 := hmodel.widen hdata.scales.trial.room.1.le
  have hShear := (hf.tests b.constants hw.transfer
    ((le_max_left _ _).trans u.secondary.freq)).1
  have hsteps := Sparse.steps_of_system (c := cl₀) (Y := Y) (Z := Z) (E₀ := E₀)
    (W₁ := W₁) (loss := loss) hw.phase hω hm₀ hs hprot he
    (le_max_left _ _) (le_max_right _ _) hShear hw.moments u.secondary.gains
    u.secondary.upper u.secondary.lower u.budget hdata rfl hc b.constants b.small
    b.visits hguide.factors le_rfl u.inner u.outer u.window u.tiny ho hf hw.fourth
    u.unit u.amplitude u.boost hp h0 hmodel.inside hdrift hτ hy.toPassage hE hm hold
  obtain ⟨w,ht⟩ := Sparse.readings_of_system (c := cl₀) (Y := Y) (Z := Z) (E₀ := E₀)
    (x := samples₀) hdata u.band.chosen.2.2.2.1 rfl hguide hc b.constants b.small
    hw.transfer u.band.width u.secondary.past u.secondary.duration s.exponent hw.growth
    u.inner u.outer u.window u.tiny ho hf hw.fourth u.unit u.amplitude u.boost
    hp he h0 hmodel.inside hdrift hτ hy.toPassage hE hm (fun t => (hsteps t).2)
    ⟨u.angle.le,le_rfl⟩
  refine ⟨w,fun t => ?_⟩
  obtain ⟨_,_,ht₀,hB,_,_,_,_,hread⟩ := ht t
  exact ⟨(hsteps t).1,ht₀,hB,hread⟩

end Damping.Clusters.Certified

