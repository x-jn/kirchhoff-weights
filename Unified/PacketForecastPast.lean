module

public import Unified.PacketForecastReady
public import Unified.PacketBandsPrefix
public import Weights.ClusterConsumption
public import Weights.ClusterPropagate
public import Damping.SpectralOldTerminal

@[expose] public section

/-! # Actual loss and oscillation at the last old middle -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified Kirchhoff.Unified.Stage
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

open Kirchhoff.Weights.Cluster (tolerance central oscillation stage_parameter_scale Candidate)
open Kirchhoff.Unified.Forecast.Packet (initial)
open Waits (cutoff)

theorem tolerance_fourth {a R α : ℝ} {Z S H : ℕ → ℝ}
    (h : Ready a R α Z S H K) (hα : 2*α ≤ R) (l : ℕ) :
    tolerance (Waits.freq R a l) ≤ cutoff α S l ^ 4 := by
  rw [tolerance,cutoff,← Real.exp_natCast_mul,Real.exp_le_exp]
  have hr := hα.trans (Waits.le_freq h.rpos.le h.growth.le l)
  have hh := (h.upper l).trans (h.long_le h.small l)
  have ht := mul_le_mul hr hh (zero_le_one.trans (h.Sle l))
    (Waits.freq_pos h.rpos h.apos l).le
  norm_num
  nlinarith only [ht]

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}

local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

abbrev terminal (x : PacketShot d c p M) (K : ℕ) : Forecast.Packet.State d.points d.radius :=
  initial (d.forecast K M) (support M) (x.g.arc x.path x.κ x.cl.N 0)
    (x.cl.energyAt x.path x.cl.N)

theorem Valid.forecast_energy (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (he : ∀ j, e j ≤ width K) :
    |x.cl.energyAt x.path x.cl.N - E₁| ≤
      c.packetCost * (Stage.count (width K) * total s.a d.R V₁ H₁) := by
  have hready : Ready s.a d.R (μ/4) V₁ x.cl.short x.cl.long K := by
    rw [x.short,x.long]
    exact hw.budget.ready
  have hMH : s.A ≤ c.H := (le_self_pow₀ s.cap (by decide : (2:ℕ) ≠ 0)).trans c.limits.upper
  have he₀ : (x.cl.packetPath x.path x.κ).value 0 = E₁ := h.initial_state
  have hu := h.agreement.value_le x.cl.N le_rfl
  have hl := h.agreement.terminal_energy (h.trials.scale x.t) (h.trials.window x.t)
    h.trials.ceiling (zero_le_one.trans c.large.le)
    (fun i _ => stage_parameter_scale d.F PacketScale.beta_one d.inside hready s.cap hMH
      d.readings.cap d.readings.active (support M) x.cl.out i)
    (hready.sum_radius (h.allowed he) _)
  rw [he₀] at hu hl
  change E₁ - c.packetCost * (Stage.count (width K) * total s.a d.R V₁ x.cl.long) ≤
    x.cl.energyAt x.path x.cl.N at hl
  rw [x.long] at hl
  change x.cl.energyAt x.path x.cl.N ≤ E₁ at hu
  rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub]
  exact sub_le_comm.mp hl

theorem forecast_central (x : PacketShot d c p M) :
    central (x.g.arc x.path x.κ x.cl.N 0) = x.g.point x.path x.κ x.cl.N :=
  Candidate.central_initial ..

theorem Valid.forecast_error (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (hr : u.ForecastAt d.R) (i : support M) :
    ‖oscillation (x.g.arc x.path x.κ x.cl.N 0) i‖ ≤ cutoff (μ/4) S₀ i.val.1 ^ 4 := by
  rw [oscillation,x.forecast_central]
  exact (h.trials.terminal_packet x.t le_rfl i).trans
    (tolerance_fourth hw.budget.ready hr.reserve _)

end PacketShot
end Damping.Clusters.Certified
