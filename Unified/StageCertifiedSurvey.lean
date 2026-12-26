module

public import Unified.StageSignedSurvey
public import Unified.TrialPlan

@[expose] public section

/-!
# Trial measurements at the selected scale

The projection to the transfer and loss data uses the two clocks
of the fixed band choice. Its arguments refer only to the forecast,
the previous shot if present, and the actual section openings.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Transfer.Modal (Trace)
open Sparse (runTrace)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {out : ℕ → ℕ}
    {v : Forecast.State Label} {G d₀ T₀ : ℝ}
    {X : Label → ℕ → ℝ × ℝ} {loss τ : ℕ → ℝ} {prior : Trace Label}

local notation "β₀" => (1/2000 : ℝ)
local notation "energy₀" => (1001/2000 : ℝ)
local notation "cl₀" => signedClock s.P p (M+1) (s.trialS R) (s.trialH R) out
local notation "A₀" => Forecast.Native.physical s.m s.a 1 (18/5) ω R
local notation "start₀" => Select.candidateStart s.a R β₀ ω γ K M (A₀ M) (A₀ (M+1)) v
local notation "φ₀" => (fun e => signedValue (factors z) s.X s.frame
  (UniformInverse.Layout.kind (Clock.m cl₀) e))
local notation "box₀" => Clock.forecastBox cl₀ start₀ X φ₀ s.a R (μ/4) μ
  u.κ.leading u.q.J energy₀ (s.trialU R) K loss

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem Plan.AtScale.survey (h : u.AtScale R)
    (hw : ∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1)
    (hp : Allowed (s.trialS R) (s.trialH R) (width K) out)
    (hτ : (cl₀).Centers s.P (factors z) s.frame τ)
    (hmodel : Forecast.Model s.a R (μ/4) β₀ energy₀ b.Z G u.ξ
      (s.trialU R) (s.trialS R) (s.trialH R) ω γ K (width K) M
      (closedBall (β₀,energy₀) s.δ) (A₀ M) (A₀ (M+1)) v)
    (hx : Clock.Models (c := cl₀) box₀ ((start₀).samples (cl₀) X energy₀ loss) (μ/4) K)
    (hprev : (cl₀).EarlierShot s.a R (μ/4) μ β₀ energy₀ d₀ T₀ c.H c.T c.d c.v ω γ
      (s.trialU R) 1 τ X loss prior)
    {r : (box₀).box → Run}
    (ha : (cl₀).Passage s.a R β₀ ω (dragOf β₀ ω γ) 1 (fun _ => c.T) τ
      (fun _ => c.d) (fun _ => c.v) (fun t : (box₀).box => t.val) r)
    (hE : ∀ j, (box₀).E₀ j + (box₀).energyRad j ≤ c.H)
    (hmargin : ∀ t : (box₀).box, ∀ j ≤ (cl₀).N, c.m^2 ≤ (cl₀).margin β₀ t.val j) :
    ∀ t : (box₀).box, (cl₀).Measurements start₀ u.κ u.j s.a R (μ/4) μ (s.trialU R) K
      ((cl₀).center M + out M) (runTrace (cl₀) β₀ ω γ (r t)) prior := by
  have hr := s.room.toSectionRoom.toJointRoom
  have hs := h.data.data.scales
  have hquad := h.phase.setup.quad ω hw M
  have hmarks := h.phase.marks ω R M h.phase.setup.ready.ready.clock.rpos hquad
  exact Clock.signed_survey (M := M) (out := out) (r := r) (Y := X) (v := v)
    (loss := loss) (τ := τ) (G₀ := G) (hf := s.frame) (u := s.m) (P := s.P)
    (X := s.X) (b := factors z) (ω := ω) (γ := γ) (prior := prior)
    u.primary u.secondary hs.uniform c.floor b.ceiling b.time hs.shift
    hr.toRoom (Select.marked_patches hr) u.band.small.le (by norm_num) (by norm_num)
    h.small u.band.chosen.factor_inside hw hquad s.low_sign c.parameters c.marks c.velocity
    c.aperture.small h.timer u.timer u.neighborhood hτ hmodel hmarks hp hx hprev
    (h.frequencies ω hw) h.fourth u.unit u.amplitude u.boost ha hE hmargin

end Damping.Clusters.Certified
