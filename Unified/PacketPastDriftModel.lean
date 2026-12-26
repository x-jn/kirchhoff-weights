module

public import Unified.PacketPastDrift
public import Unified.PacketPastDriftModelOld
public import Unified.PacketBandsPast
public import Unified.BridgePrior
public import Damping.SpectralPacketPrefix

@[expose] public section

/-!
# Edge drift for the whole trial model

The old readings use the exact retained packet and the new edge uses
the moving forecast. The drift constant on either part is fixed
before the inverse radius is chosen.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Weights.Phase (width outgoing)
open Kirchhoff.Weights.Cluster (packetDrift)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Bootstrap (pureWeight EdgeDrift)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e f out : ℕ → ℕ} {cl : Clock Bool p (M+1)}

local notation "β₁" => (1/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

theorem BandBounds.forecast_le_drift (b : BandBounds c) :
    Forecast.drift β₁ b.Z ≤ b.drift := (le_max_right ..).trans (le_max_right ..)

theorem BandBounds.Z_le_drift (b : BandBounds c) : b.Z ≤ b.drift :=
  (Forecast.Packet.drift_lower β₁ ((Real.one_le_exp_iff.mpr zero_le_one).trans b.large)).trans
    b.forecast_le_drift

theorem PacketShot.Valid.retained_drift {x : PacketShot d c p M}
    (hx : x.Valid u B C e) (hw : d.AtPlan u B C)
    (hr : Clock.RetainedClock x.cl cl)
    (hz : packetDrift (Arcs.ceiling c.H) c.T s.A ≤ b.Z)
    (j : Fin M) (i i' : cl.Time j.castSucc) (hi : i'.val = i.val+1) :
    dist ((x.pastData K).model cl j.castSucc i) ((x.pastData K).model cl j.castSucc i') ≤
      pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out j.castSucc i.val * b.drift := by
  rw [(x.pastData K).model_old cl j.castSucc j.isLt i,
    (x.pastData K).model_old cl j.castSucc j.isLt i']
  have hs : Stage.Schedule s.a d.R V₁ cl.short cl.long := by
    rw [← hr.short,← hr.long]
    exact x.schedule
  exact (hr.reindex_drift (hx.edge_drift hw) j.castSucc j.isLt i i' hi).trans
    (mul_le_mul_of_nonneg_left (hz.trans b.Z_le_drift) (hs.radius_pos ..).le)

namespace PacketScale

variable {g : PastData d K M} {T : Label → ℕ → Directions.Op}

theorem Prior.drift
    (h : d.Prior u B C e T g) (hw : d.AtPlan u B C) (hm : d.Model u M g.state)
    (hc : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (ho : outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hp : Allowed S₁ H₁ (width K) out)
    (hz : packetDrift (Arcs.ceiling c.H) c.T s.A ≤ b.Z) :
    EdgeDrift (g.model cl)
      (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift := by
  have hS : cl.short = S₁ := congrArg Clock.short hc
  have hH : cl.long = H₁ := congrArg Clock.long hc
  have hO : cl.out = out := congrArg Clock.out hc
  have hs := hw.budget.ready.toSchedule
  have hn := hm.paths
  rw [← hS,← hH] at hp hs hn
  rw [← hO] at hp
  rw [← max_eq_left b.forecast_le_drift]
  refine Bootstrap.model_drift (c := cl) hs hp ?_ hn (g.model_last cl)
  intro j i i' hi
  unfold pureWeight
  rw [Bootstrap.old_node]
  cases h with
  | zero => exact Fin.elim0 j
  | step hx _ _ _ _ =>
    exact hx.toValid.retained_drift hw (hx.toValid.retained hc ho he) hz j i i' hi

end PacketScale
end Damping.Clusters.Certified
