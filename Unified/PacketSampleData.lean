module

public import Unified.PacketSampleScale
public import Unified.PacketSampleTrial
public import Unified.PacketBandsTests

@[expose] public section

/-!
# Passive transfers on the entire packet trial box

Every required source comparison uses the true moving section
parameters. The chosen outgoing waits and the prepared bands are
common to the whole box.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors anchor)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

namespace PacketScale

open MeasureTheory
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Cascade.EdgeTypes (I)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift pureWeight)
open Damping.Transfer.Modal (PacketSample)

variable {B C : ℝ} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {t : PacketSample cl s.X (factors z) (closedBall anchor u.ν)}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase (outgoing PreparedBands)

variable {T : Label → ℕ → Directions.Op} {e' : ℕ → ℕ}

local notation "route₀" => itinerary s.P b₁

set_option maxRecDepth 4096 in
set_option maxHeartbeats 660000 in
theorem Held.sample_data
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hold : d.Held u cl hN hs (fun x : (box₀).box => x.val) stop e T)
    (h : d.AtPlan u B C) (hpast : u.Past C d.R) (hcost : u.SampleAt d.R)
    (he : outgoing S₁ H₁ e' = out)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall anchor (u.ν/2))
    (hd : EdgeDrift model (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    (hτ : cl.Centers s.P b₁ s.frame τ)
    (q : (sys).Trials (fun x : (box₀).box => x.val) stop L₁ c.H B C)
    (ht : (sys).Stops (fun x : (box₀).box => x.val) τ (fun _ => c.d) (fun _ => c.v) stop)
    (hshift : ∀ x : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((sys).sourceParams x.val (stop x) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (hband : ∀ x : (box₀).box, PreparedBands route₀ S₁ H₁ e' K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω x.val (stop x)) u.q.B u.q.c u.θ μ) :
    ∀ x : (box₀).box, Passive.PacketData u.q (μ/4) μ S₁ H₁ e' K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω x.val (stop x)) ((sys).phaseTime x.val (stop x)) route₀ := by
  intro x
  obtain ⟨w₀,hY,hparams,hsmall⟩ := h.hw.sample_table («sys» := sys) hcost hp hcl
    hm hin hd x (stop x) (hshift x)
  have hclose := h.sample_close (t := w₀) (hN := hN) (hs := hs)
    (f := fun x : (box₀).box => x.val) (κ := stop)
    hpast (congrArg Clock.short hcl) (congrArg Clock.long hcl) hτ q ht x
    (cl.matches_box cl.trial_anchored x) (cl.small_box x (fun _ _ => rfl)) hY hparams
  exact hold.data (t := w₀) (A := c.sampleGain) h hpast he hp hcl hτ q ht x
    (u.inner.trans u.reference) hclose hsmall (hband x)

end PacketScale
end Damping.Clusters.Certified
