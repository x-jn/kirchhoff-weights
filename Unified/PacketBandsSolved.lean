module

public import Unified.PacketBandsPrepared
public import Unified.PacketBandsPrefix
public import Unified.PacketFutureScale
public import Damping.SparseGeometry

@[expose] public section

/-!
# The passive estimates retained by a solved trial

The prepared data at time zero and the passive equations needed
for the next extension both follow from the same fixed point.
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
open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "P₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B false
local notation "Q₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B true

structure Solved (x : PacketShot d c p M) (u : Plan b μ K z) (B C : ℝ)
    (e : ℕ → ℕ) : Prop extends Valid x u B C e where
  target_eq : x.target = Bootstrap.evaluate (signedTable x.cl.m (factors z) s.X s.frame)
    (x.g.sourceParams x.path x.κ)
  prepared : x.cl.Prepared μ x.path
  record : Clock.PacketSystem.Record x.cl u.q s.a d.R (μ/4) μ e K route₀ u.θ P₀ Q₀
    x.target x.path (x.g.phaseTrace β₁ γ d.ω x.path x.κ) x.transfer

theorem Valid.solved (h : x.Valid u B C e)
    (hw : d.AtPlan u B C) (he : ∀ j, e j ≤ width K)
    (hband : PreparedBands route₀ S₀ H₁ e K M x.transfer u.q.B u.q.c u.θ μ)
    (ht : Passive.PacketData u.q (μ/4) μ S₀ H₁ e K M x.transfer
      (x.g.phaseTime x.path x.κ) route₀)
    {X : x.box.box → x.cl.State} (hx : X x.t = x.target)
    (htarget : x.target = Bootstrap.evaluate (signedTable x.cl.m (factors z) s.X s.frame)
      (x.g.sourceParams x.path x.κ))
    (hs : x.box.Solves P₀ Q₀ (fun y => x.cl.report (x.g.response y.val (x.stop y))) X
      (fun y => x.cl.bandProducts e K (x.g.matrix y.val (x.stop y)))
      (fun y => x.g.transfer y.val (x.stop y)) (fun y => x.g.exponent y.val (x.stop y))
      (fun y => x.g.cost y.val (x.stop y)) x.t) :
    x.Solved u B C e := by
  have hh := hw.hw.data.data.scales
  have hu : Passive.Uniform u.q s.a d.R (μ/4) μ V₁ x.cl.short x.cl.long K (width K) := by
    rw [x.short,x.long]
    exact hh.uniform
  have hS : ∀ j, x.cl.short (j+1) ≤ 2*x.cl.short j := by
    rw [x.short]
    exact hh.short
  have hg : ∀ i ∈ support M, 0 ≤ γ (d.ω i) ∧ 1 + γ (d.ω i) ≤ V₁ i.1 := by
    intro i _
    have hf := (hw.hw.frequencies d.ω hw.hω).labels i
    exact ⟨hf.sign,hf.ceiling⟩
  have hsel := u.band.chosen.2.2.2.1
  have hp := (x.cl.selected_periods (congrArg Clock.tag x.fixed) hsel).1
  have hrate := (b.guide u.band.chosen s.r le_rfl).rate
  have hsmall : x.cl.Small (μ/4) x.path :=
    fun l j => (x.t.property.2.2.1.1 l j).trans (h.radius l j)
  have ho := h.outgoing
  rw [← x.short,← x.long] at ho hband ht
  obtain ⟨hr,hp₀⟩ := Clock.PacketSystem.record_prepared (g := x.g) (t := x.t)
    (stop := x.stop) (X := X) hu (h.allowed he) ho PacketScale.beta_one hg
    hsel.profiles.hyper_left hsel.profiles.hyper_right u.band.large hS hrate hp
    (d.centre c x.start x.θ x.schedule x.path x.κ) hband ht hsmall hs
  rw [hx] at hr
  exact ⟨h,htarget,hp₀,hr⟩

end PacketShot
end Damping.Clusters.Certified

