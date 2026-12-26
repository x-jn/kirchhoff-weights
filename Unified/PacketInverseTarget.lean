module

public import Unified.PacketInverseContinuous
public import Unified.PacketInverseActive
public import Unified.TrialClosure
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# The target evaluated at all trial parameters

Both parameter coordinates at each node are continuous. Combining
their range with the estimates on the signed references gives
continuity on the entire trial box.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Weights.Inverse (Energy EndComparisons budget)
open Kirchhoff.Weights.Cluster (Band Packets)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ}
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
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "box₀" => cl.trial s.a R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y Z E₀
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "X₀" => evaluate ref₀ model


variable {L : ℕ → support (M+1) → ℝ} {B C : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_target (hw : u.AtScale R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a R (μ/4) u.D V₁ Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
    (hq : sys.Trials (fun t : (box₀).box => t.val) stop L c.H B C)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) (sys.sourceParams t.val (stop t) e i) ≤
        weight s.a R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (energyCap s.a u.κ.leading μ+1)) :
    Continuous (fun t : (box₀).box => evaluate ref₀ (sys.sourceParams t.val (stop t))) := by
  subst cl
  have h := hw.data.data
  have hr := (h.at_clock (c := signedClock s.P p (M+1) S₁ H₁ out) rfl hp).1
  have ht := h.scales.trial
  exact hq.target_continuous hr ht.const.2.2.2.1
    (fun t => (ht.packet_bound (c := signedClock s.P p (M+1) S₁ H₁ out)
      (t := t) (q := sys.sourceParams t.val (stop t)) hm hin hr (hshift t)).1)

end Damping.Clusters.Certified
