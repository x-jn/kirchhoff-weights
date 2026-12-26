module

public import Unified.PacketForecastRemoval
public import Unified.PacketForecastPast
public import Unified.PacketForecastInputs
public import Unified.PacketForecastConclusions
public import Damping.SpectralPacketFollows

@[expose] public section

/-! # The first and all subsequent packet forecasts -/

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

theorem _root_.Damping.Clusters.Certified.PacketScale.AtPlan.forecast_zero
    (hw : d.AtPlan u B C) (ha : u.ForecastAt d.R) :
    d.Model u 0 ⟨0,E₁⟩ := by
  obtain ⟨hp,hq⟩ := hw.forecast_marks 0
  exact ha.conditions.predict_zero (d.forecast_frame K 0) (hw.edgeBox 0)
    b.mark b.square ((zero_le_one.trans s.grows.le).trans b.mark)
    u.forecast_slow hw.forecast_region hp hq c.packetCost_nonneg

theorem Follows.controlled (h : x.Follows u) (hw : d.AtPlan u B C) : x.Controlled u := by
  have ht := hw.hw.data.data.scales.trial
  obtain ⟨_,hJ,hH,hL,_⟩ := ht.const
  have hD := coarse_ge ht.ready.apos u.band.positive hH hJ hL u.D
  refine ⟨fun j i => closedBall_subset_closedBall (half_le_self ht.room.1.le) (h.1 j i),?_⟩
  intro j i l
  exact (h.2 j i l).trans (mul_le_mul_of_nonneg_left hD
    (mul_nonneg (x.schedule.radius_pos _ _).le (UniformInverse.Profile.weight_pos _ _ _ _).le))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Solved.forecast (h : x.Solved u B C e)
    (hw : d.AtPlan u B C) (ha : u.ForecastAt d.R)
    (he : ∀ j, e j ≤ width K) (hx : x.Follows u) :
    d.Model u (M+1) (x.terminal K) := by
  have hI : (d.forecast K (M+1)).old ⊆ support (M+1) :=
    fun _ hi => (Finset.mem_sdiff.mp (Forecast.old_passive K (M+1) hi)).1
  obtain ⟨hp,hq⟩ := hw.forecast_marks (M+1)
  refine ha.conditions.predict_initial (d.forecast_frame K (M+1)) (hw.edgeBox (M+1))
    (fun i _ => d.forecast_nonneg K (M+1) i)
    b.mark b.square ((zero_le_one.trans s.grows.le).trans b.mark)
    u.forecast_slow hw.forecast_region hp hq hI
    (h.toValid.forecast_energy hw he) ?_ ?_
  · intro i hi
    rw [x.forecast_central]
    exact h.forecast_old hw he (hx.controlled hw) ⟨i,hI hi⟩ hi
  · exact fun i hi => h.toValid.forecast_error hw ha ⟨i,hI hi⟩

end PacketShot
end Damping.Clusters.Certified
