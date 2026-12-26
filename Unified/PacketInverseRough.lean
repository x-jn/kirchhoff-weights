module

public import Unified.PacketInverseSolved
public import Unified.PacketInverseTight

@[expose] public section

/-!
# Coarse estimate before tightening the physical solution
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open Kirchhoff.Weights.Cluster (spectralParam stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Metric MeasureTheory Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Inverse (Shots threshold)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs

local notation "X₀" => evaluate ref₀ model
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))


open Kirchhoff.Weights.Inverse (NodeBound)
open Kirchhoff.Unified.Stage.Bootstrap (pureWeight)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem AtPlan.solution_rough (hw : d.AtPlan u B C)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (τ : ℕ → ℝ) {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))

    (y : (box₀).box) :
    let x := d.solution c hcl hN hs τ box₀ stop y z
    NodeBound cl.m I (μ/4) (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out)
      (x.path.1 - x.target) (TightPlan.rough u) := by
  subst cl
  let cl := signedClock s.P p (M+1) S₁ H₁ out
  have h := hw.hw.data.data
  have hr := (h.at_clock (c := cl) rfl hp).1
  exact (h.scales.trial.packet_bound (c := cl) (t := y)
    (q := (d.system c cl hN (fun _ => 1) hs).sourceParams y.val (stop y))
    hm hin hr (hshift y)).2

end Damping.Clusters.Certified.PacketScale
