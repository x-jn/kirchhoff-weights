module

public import Unified.BridgeNear
public import Unified.PacketArcPlan
public import Unified.PacketFutureOutput

@[expose] public section

/-!
# Active rows of an opened box

The pure comparison of the measured section is needed only on the
appended edge. On the common clock the fixed-input and mixed estimates
use the nominal parameter.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (Energy Shots threshold reserve)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift)
open Metric Filter

variable {d : PacketScale s U w} {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

variable {X : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
  {model : Parameters cl.m (ℝ × ℝ)}

local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K X Z E₀
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame
local notation "ideal₀" => fun e (i : cl.Time e) =>
  signedPath s.P (factors z) s.frame (cl.m.kind e) i.val

namespace PacketScale

variable {τ : ℕ → ℝ} {req : PacketDemand}

set_option warningAsError true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem AtPlan.appended
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    (hw : d.AtPlan u B C) (hr : u.Rates req) (hpast : u.Past C d.R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ X ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (ho : d.Opened u B C cl box₀ hN hs τ stop)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((d.system c cl hN (fun _ => 1) hs).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) *
          (Stage.energyCap s.a u.κ.leading μ+1)) :
    ∀ t : (box₀).box, NewComparisons (m := cl.m) s.a 1 (18/5) (factors z) (signedCut s.P)
      ((d.system c cl hN (fun _ => 1) hs).sourceParams t.val (stop t)) t.val.1
      (cl.report ((d.system c cl hN (fun _ => 1) hs).response t.val (stop t))) (box₀).w (μ/4) u.radii.B₁ := by
  intro t e he i j hj
  have hq : ∀ e i, (d.system c cl hN (fun _ => 1) hs).sourceParams t.val (stop t) e i ∈ closedBall (β₁,E₁) u.ν := by
    subst cl
    let cl' := signedClock s.P p (M+1) S₁ H₁ out
    have hf := (hw.hw.data.data.at_clock (c := cl') rfl hp).1
    exact (hw.hw.data.data.scales.trial.packet_bound (c := cl') (t := t) hm hin hf (hshift t)).1
  have hu := hw.output (hs := hs) (hN := hN) (κ := stop)
    (f := fun t : (box₀).box => t.val) hpast (congrArg Clock.short hcl)
    (congrArg Clock.long hcl) ho.centers rfl ho.trials ho.stops t
    (cl.matches_box ho.anchored t) (ho.margin t)
    (cl.small_box t (fun _ _ => rfl)) hq (hw.active (Z := Z) (E₀ := E₀) hp hcl hm hin t) e i j hj
  have hstart : cl.center M ≤ cl.stamp e i :=
    (congrArg cl.center he).symm.trans_le (cl.stamp_mem e i).1
  have hstep : Stage.radius s.a d.R V₁ cl.short cl.long cl.out (cl.stamp e i) ≤
      (box₀).w e i.val :=
    Damping.Extension.radius_le_weight
      (r := Stage.radius s.a d.R V₁ cl.short cl.long cl.out)
      (α := μ/4) hstart (delta_pos (μ/4) cl.short K M).le
  have hr₀ := hs.radius_pos cl.out (cl.stamp e i)
  have hpos : 0 ≤ packetNew s.A c.H c.T c.v :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu.ordinary) hr₀
  have hc := mul_le_mul hstep hr.arcs.new hpos (hr₀.le.trans hstep)
  refine ⟨hu.ordinary.trans hc,?_⟩
  intro k hk
  obtain ⟨F,G,hF,hG,hFG⟩ := hu.exterior k hk
  exact ⟨F,G,hF,hG,hFG.trans hc⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem AtPlan.active_rows
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    (hw : d.AtPlan u B C) (hr : u.Rates req) (hpast : u.Past C d.R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ X ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hd : EdgeDrift model (Bootstrap.pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (ho : d.Opened u B C cl box₀ hN hs τ stop)
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((d.system c cl hN (fun _ => 1) hs).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) *
          (Stage.energyCap s.a u.κ.leading μ+1))
    (hold : ∀ t : (box₀).box, OldComparisons (m := cl.m) s.a 1 (18/5) (factors z) (signedCut s.P)
      (fun _ _ => (β₁,E₁)) X t.val.1 (cl.report ((d.system c cl hN (fun _ => 1) hs).response t.val (stop t))) (box₀).w
      (μ/4) u.radii.B₁ (reserve u.radii.ρ u.radii.H₂ u.q.J)) :
    ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P (factors z) s.frame)
      (box₀).α (box₀).w X t.val.1 (cl.report ((d.system c cl hN (fun _ => 1) hs).response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J) :=
  hw.hw.packet_shots (sys := d.system c cl hN (fun _ => 1) hs) (Z := Z) (E₀ := E₀) (stop := stop) hp hcl hm hin hd hshift hold
    (hw.appended (hN := hN) (hs := hs) (stop := stop) hr hpast hp hcl hm hin ho hshift)

end PacketScale
end Damping.Clusters.Certified
