module

public import Unified.PacketInverseParameters
public import Unified.PacketInverseOld
public import Unified.PacketBandsSolved
public import Unified.PacketBandsReindex
public import Damping.SpectralOldPacket
public import Damping.SpectralPacketRates

@[expose] public section

/-!
# The two prefix conditions from the preceding signed trial

The numerical estimates for the true stops and stiffness feed both
the old angle test and the passive recurrence comparison.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketShot

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open Kirchhoff.Weights.Cluster (spectralParam stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {req : PacketDemand}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {x : PacketShot d c p M} {e e' out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Solved.packet_prefixes (h : x.Solved u B C e)
    (hw : d.AtPlan u B C) (hrate : u.Rates req)
    (hcl : cl = signedClock s.P p (M+1) S₀ H₁ out)
    (ho : Weights.Phase.outgoing S₀ H₁ e' = out) (he : ∀ j < M, e' j = e j)
    (hy : ∀ l : Fin (M+1), l.val < M → ∀ i j, Y₀ l i j = x.point (cl.label l i j) (cl.stamp l i))
    (hz : ∀ i : cl.Slot, ∀ v : i.Local cl.N, i.index v ≤ cl.center M →
      (cl.slotLabel i).1+K+3 ≤ M/4 → Z i v = x.point (cl.slotLabel i) (i.index v))
    (hm : ∀ j : Fin M, ∀ i : cl.Time j.castSucc, model j.castSucc i =
      x.g.edgeReading x.path x.κ j.val (cl.stamp j.castSucc i))
    {κ : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hq : (sys).Trials (fun t : (box₀).box => t.val) κ
      (stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))) c.H B C)
    (hh : ∀ t : (box₀).box,
      OldHistory (b := s.a) (R := d.R) (D := fun i => spectralParam β₁ γ (d.ω i))
        (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside)) x.g sys
        (μ/4) V₁ K (pastBound c.H c.T C u.oldRate) b.Z u.oldRate x.path t.val x.κ (κ t))
    (t : (box₀).box) :
    PassivePrefix cl u.q s.a d.R (μ/4) μ V₁ e' K route₀ F₁ G₁ Y₀ Z
      ((sys).phaseTrace β₁ γ d.ω t.val (κ t)) ((sys).external s.a d.R β₁ γ d.ω t.val (κ t)) ∧
    PrefixLines cl u.q s.a d.R (μ/4) μ V₁ e' K route₀ u.θ F₁ G₁ Y₀ (evaluate ref₀ model)
      ((sys).external s.a d.R β₁ γ d.ω t.val (κ t)) := by
  have hc : Clock.Retiming x.cl cl.previous := h.toValid.retiming hcl ho he
  have hg := b.guide u.band.chosen s.r le_rfl
  have heq : cl.out = Weights.Phase.outgoing cl.short cl.long e' := by
    rw [congrArg Clock.short hcl,congrArg Clock.long hcl,congrArg Clock.out hcl]
    exact ho.symm
  refine h.record.prefixes (c := cl) hc (fun j hj => (he j hj).symm) u.band.large
    hg.route hg.rate u.band.positive.le heq rfl rfl rfl (h.toValid.reindexed hc hy) ?_
    (x.reindexed_slots (h.toValid.retained hcl ho he) hz) ?_
  · rw [h.target_eq]
    exact retained_evaluate (model := model) hc (signedValue b₁ s.X s.frame) hm
  have hf := hw.hw.frequencies d.ω hw.hω
  have ht := (hf.tests b.constants hw.hw.transfer
    ((le_max_left s.A s.L).trans u.secondary.freq)).2
  refine hq.changes (g₀ := x.g) (z₀ := x.path) (κ₀ := x.κ) t hc hs u.j.hL ht
    u.secondary.gains (zero_le_one.trans u.oldRate_one) hrate.inverse rfl rfl rfl ?_
    (hh t).time (hh t).field
  intro j hj
  exact h.trials.phaseControl x.t (hj.trans_eq hc.N)

end Damping.Clusters.Certified.PacketShot
