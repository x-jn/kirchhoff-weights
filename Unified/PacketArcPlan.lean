module

public import Unified.PacketArcInputs
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# Active rows for a signed clock at the chosen scale
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift)
open Kirchhoff.Weights.Inverse (Energy Shots threshold reserve)
open Kirchhoff.Weights.Cluster (Band Packets)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : cl.PacketSystem D₁ r ν₁} {model : Parameters cl.m (ℝ × ℝ)}
    {Y : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "box₀" => cl.trial s.a R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y Z E₀
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Plan.AtScale.packet_shots (hw : u.AtScale R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a R (μ/4) u.D V₁ Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hd : EdgeDrift model (Bootstrap.pureWeight cl.m s.a R V₁ cl.short cl.long cl.out) b.drift)
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) (sys.sourceParams t.val (stop t) e i) ≤
        weight s.a R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (energyCap s.a u.κ.leading μ+1))
    (hold : ∀ t : (box₀).box, OldComparisons s.a 1 (18/5) b₁ (signedCut s.P)
      (fun _ _ => (β₁,E₁)) Y t.val.1 (cl.report (sys.response t.val (stop t))) (box₀).w
      (μ/4) u.radii.B₁ (reserve u.radii.ρ u.radii.H₂ u.q.J))
    (hnew : ∀ t : (box₀).box, NewComparisons s.a 1 (18/5) b₁ (signedCut s.P)
      (sys.sourceParams t.val (stop t)) t.val.1
      (cl.report (sys.response t.val (stop t))) (box₀).w (μ/4) u.radii.B₁) :
    ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w Y t.val.1 (cl.report (sys.response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J) := by
  subst cl
  exact hw.data.data.packet_shots (c := signedClock s.P p (M+1) S₁ H₁ out)
    (sys := sys) (stop := stop) u.fits.budget rfl hp u.fits.radius hw.data.early
    u.fits.domains c.calibrated.room (u.inner.trans u.outer) u.band.chosen.factor_inside
    hm hin hd hshift hold hnew

end Damping.Clusters.Certified
