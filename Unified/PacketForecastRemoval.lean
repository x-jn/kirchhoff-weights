module

public import Unified.PacketForecastReady
public import Unified.PacketForecastRecord
public import Unified.PacketBandsSolved
public import Unified.TrialClosure
public import Unified.ForecastHistorySize

@[expose] public section

/-! # Decay at the old terminal middle in a solved packet trial -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (Band spectralParam)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

open Metric Bootstrap
open Kirchhoff.Weights.Inverse (NodeBound)
open Waits (cutoff incoming)
open Kirchhoff.Weights.Old (length)
open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Unified.Forecast (oldLabels)

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p (M+1)} {e : ℕ → ℕ}

local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "α₀" => (μ/4)
local notation "C₀" => coarse s.a μ u.κ.leading u.D u.q.J s.J
local notation "ref₀" => signedTable x.cl.m (factors z) s.X s.frame

def Controlled (x : PacketShot d c p M) (u : Plan b μ K z) : Prop :=
  (∀ j i, x.g.sourceParams x.path x.κ j i ∈ closedBall (β₁,E₁) u.ν) ∧
  NodeBound x.cl.m I (μ/4) (pureWeight x.cl.m s.a d.R (s.trialU d.R) x.cl.short x.cl.long x.cl.out)
    (x.path.1 - x.target) (coarse s.a μ u.κ.leading u.D u.q.J s.J)

theorem Solved.forecast_removal (h : x.Solved u B C e)
    (hw : d.AtPlan u B C) (he : ∀ j, e j ≤ width K) (hx : x.Controlled u)
    (l : x.cl.Slot) (hl : l.future = true) :
    ‖l.active x.path.1‖ ≤ u.q.E * Real.exp (-α₀ *
      (incoming x.cl.short x.cl.long (l.edge.val+1):ℝ)) := by
  have hr := hw.hw.data.data
  rw [← x.short,← x.long] at hr
  have hh := hr.scales.trial
  obtain ⟨hC,hJ,hH,hL,_⟩ := hh.const
  have hD := hC.trans (coarse_ge hh.ready.apos u.band.positive hH hJ hL u.D)
  have ht := (hr.at_clock (c := x.cl) (congrArg Clock.tag x.fixed) (h.allowed he)).2.1
  have hext : ExternalSize ref₀ I α₀ (u.q.E-1) (closedBall (β₁,E₁) u.ν) :=
    ht.weaken hL (by linarith only [u.secondary.endpoint]) hh.calm.1.gap.le
  have hy := hx.2
  rw [h.target_eq] at hy
  have hbound := hext.actual hy (fun _ _ => hh.calm.1.control hD _ _) hx.1 l.time l.external
  rw [l.future_distance hl] at hbound
  exact hbound

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem Solved.forecast_old (h : x.Solved u B C e)
    (hw : d.AtPlan u B C) (he : ∀ j, e j ≤ width K) (hx : x.Controlled u)
    (i : support (M+1)) (hi : i.val ∈ oldLabels K (M+1)) :
    length (x.g.point x.path x.κ x.cl.N i) ≤
      2*u.q.E * √(cutoff α₀ S₀ i.val.1) * cutoff α₀ S₀ i.val.1 ^ 3 := by
  have hsel := u.band.chosen.2.2.2.1
  obtain ⟨hp,hf⟩ := x.cl.selected_periods (congrArg Clock.tag x.fixed) hsel
  have hr := hw.hw.data.data.scales.uniform
  have hb := hw.edgeBox M
  have ho := h.outgoing
  rw [← x.short,← x.long] at hr hb ho
  have ht : x.cl.center (removeEdge i.val + 1) ≤ x.cl.N :=
    x.cl.strict.monotone (by have := Forecast.old_before hi; omega)
  have hs := h.record.old_size hr ho.symm hb (h.allowed he)
    (fun j hj _ => h.forecast_removal hw he hx j hj)
    (x.cl.reading_of_products hsel.profiles.hyper_left hsel.profiles.hyper_right hp hf)
    hi ht le_rfl
  have hne : i.val ≠ x.cl.omitted x.cl.N := by
    have hn : x.cl.omitted x.cl.N ∈ activeAt M := by
      rw [Clock.omitted,Clock.N,x.cl.mark_center]
      exact Restore.low_mem M true
    exact fun heq => (Finset.mem_sdiff.mp (Forecast.old_passive K (M+1) hi)).2
      (by rw [heq,Nat.add_sub_cancel]; exact hn)
  rw [← x.g.pointAt_mem x.path x.κ i,x.g.pointAt_other x.path x.κ le_rfl hne,← x.short]
  exact hs

end PacketShot
end Damping.Clusters.Certified
