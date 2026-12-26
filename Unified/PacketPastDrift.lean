module

public import Unified.PacketPastDriftEdges
public import Unified.PacketBandsSolved

@[expose] public section

/-!
# Active-parameter drift of the solved trial

This price depends only on the clock constants and the absolute
frequency cap. It is fixed before the inverse radius is chosen.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Weights.Cluster (packetDrift)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage

theorem ClockBounds.packetDrift_nonneg (c : ClockBounds s) :
    0 ≤ packetDrift (Arcs.ceiling c.H) c.T s.A :=
  Kirchhoff.Weights.Cluster.packetDrift_nonneg
    ((zero_le_one.trans c.large.le).trans (Arcs.ceiling_ge (zero_le_one.trans c.large.le)))
    c.time.le (zero_le_one.trans s.cap)

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}

theorem Valid.edge_drift (h : x.Valid u B C e) (hw : d.AtPlan u B C) :
    Bootstrap.EdgeDrift (x.g.sourceParams x.path x.κ)
      (Bootstrap.pureWeight x.cl.m s.a d.R (s.trialU d.R) x.cl.short x.cl.long x.cl.out)
      (packetDrift (Arcs.ceiling c.H) c.T s.A) := by
  have hr := hw.budget.ready
  have hf := hw.hw.frequencies d.ω hw.hω
  have hm := hw.hw.moments
  rw [← x.short,← x.long] at hr hf
  rw [← x.short] at hm
  have hs : x.cl.Small (μ/4) x.path :=
    fun l i => (x.t.property.2.2.1.1 l i).trans (h.radius l i)
  exact h.trials.source_drift x.t h.agreement (x.cl.matches_box h.anchored x.t)
    hs hr hf hm u.secondary.scale hw.budget.exponent (fun _ => rfl) (fun _ => rfl) rfl

theorem Solved.edge_drift (h : x.Solved u B C e) (hw : d.AtPlan u B C) :
    Bootstrap.EdgeDrift (x.g.sourceParams x.path x.κ)
      (Bootstrap.pureWeight x.cl.m s.a d.R (s.trialU d.R) x.cl.short x.cl.long x.cl.out)
      (packetDrift (Arcs.ceiling c.H) c.T s.A) :=
  h.toValid.edge_drift hw

end PacketShot
end Damping.Clusters.Certified
