module

public import Unified.PacketInverseRough
public import Unified.PacketInverseBound
public import Unified.PacketInverseBudget
public import Damping.SpectralPacketSource
public import Unified.PacketPastDrift
public import Unified.PacketFutureOutput

@[expose] public section

/-!
# Reusing one solution as the next prefix

Both components of the inductive bound are recovered from the
same stopped packet trajectory. The neighborhood used to compare
with the signed derivative is fixed at the choice of the scale.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix)
open Kirchhoff.Weights.Inverse (Energy)
open Metric MeasureTheory Kirchhoff.Weights.Phase

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs

variable {h : s.TightPlan μ z (packetNew s.A c.H c.T c.v)
    (Weights.Cluster.packetDrift (Arcs.ceiling c.H) c.T s.A)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem AtPlan.solution_follows (hw : d.AtPlan u B C)
    (ht : h.AtScale u d.R) (hsrc : u.SourceAt (h.near u) d.R)
    (hpast : u.Past C d.R)
    (he : ∀ j, e j ≤ width K) (_hclock : Weights.Phase.outgoing S₁ H₁ e = out)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (τ : ℕ → ℝ) {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (y : (box₀).box) (hx : (d.solution c hcl hN hs τ box₀ stop y z).Solved u B C e) :
    (d.solution c hcl hN hs τ box₀ stop y z).Follows u := by
  let x := d.solution c hcl hN hs τ box₀ stop y z
  have hq := hx.toValid.source_near hw he hsrc
  have hball : ∀ l i, x.g.sourceParams x.path x.κ l i ∈ closedBall (β₁,E₁) (u.ν/2) :=
    fun l i => closedBall_subset_closedBall (min_le_left ..) (hq l i)
  have hy := hw.solution_rough (hN := hN) (hs := hs) (stop := stop) hp hcl hm hin τ hshift y
  exact hx.tighten hw ht he hq hy (hx.edge_drift hw) (hx.output hw hpast hball hy)

end Damping.Clusters.Certified.PacketScale
