module

public import Unified.PacketForecastLaw
public import Unified.PacketForecastModel
public import Unified.PacketBandsShot

@[expose] public section

/-!
# One packet scale for the entire induction

The multiplicative constant of the old energy deficit covers
all periods in the previous prefix. It is fixed before taking R
large and is independent of the selected extra waits.
-/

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

open Filter Metric

def ClockBounds.packetCost (c : ClockBounds s) := 4 * Arcs.ceiling c.H * c.T

theorem ClockBounds.packetCost_nonneg (c : ClockBounds s) : 0 ≤ c.packetCost :=
  mul_nonneg (mul_nonneg (by norm_num)
    ((zero_le_one.trans c.large.le).trans (Arcs.ceiling_ge (zero_le_one.trans c.large.le))))
    c.time.le

structure Plan.ForecastAt (u : Plan b μ K z) (R : ℝ) : Prop where
  reserve : 2*(μ/4) ≤ R
  conditions : Forecast.Packet.Conditions s.a R (μ/4) β₁ s.A s.L b.Z u.q.E
    (b.N*b.N) c.packetCost u.ξ (width K) (s.trialU R) (s.trialS R) (s.trialH R)

theorem Plan.forecast_at (u : Plan b μ K z) : ∀ᶠ R : ℝ in atTop, u.ForecastAt R := by
  have ha := u.band.positive
  filter_upwards [eventually_ge_atTop (2*(μ/4)),
    Forecast.Packet.uniform s.trial_family (show 0 < μ/4 by positivity) b.large
      (zero_le_one.trans s.cap) u.q.hE u.margin β₁ s.L (b.N*b.N) c.packetCost (width K)]
    with R h h'
  exact ⟨h,h'⟩

theorem Plan.forecast_slow (u : Plan b μ K z) : s.A * s.a⁻¹ ^ K ≤ Transfer.slowThreshold b.Z :=
  (mul_le_mul_of_nonneg_right (le_max_left _ s.L)
    (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans s.grows.le)) K)).trans
    u.band.width.slow_only

namespace PacketScale
variable (d : PacketScale s U w)

abbrev forecastOrbit (m : ℕ) := Forecast.Native.physical s.m s.a 1 (18/5) d.ω d.R m

abbrev Model (u : Plan b μ K z) (M : ℕ) (t : Forecast.Packet.State d.points d.radius) :=
  Forecast.Packet.Model s.a d.R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ
    (s.trialU d.R) (s.trialS d.R) (s.trialH d.R) K (width K) M
    (d.forecast K M) (closedBall (β₁,E₁) s.δ)
    (d.forecastOrbit M) (d.forecastOrbit (M+1)) t

variable {d}

theorem AtPlan.forecast_marks (h : d.AtPlan u B C) (M : ℕ) :
    Forecast.Marked (d.forecastOrbit M) (closedBall (β₁,E₁) s.δ) M b.N b.N ∧
    Forecast.Marked (d.forecastOrbit (M+1)) (closedBall (β₁,E₁) s.δ) (M+1) b.N b.N := by
  have hp := h.hw.phase.marks d.ω d.R M h.budget.ready.rpos (h.hw.phase.setup.quad d.ω h.hω M)
  exact ⟨hp false,hp true⟩

theorem AtPlan.forecast_region (h : d.AtPlan u B C) (x : Forecast.Parameter)
    (hx : ‖x-(β₁,E₁)‖ ≤ u.ξ) : x ∈ closedBall (β₁,E₁) s.δ := by
  rw [mem_closedBall,dist_eq_norm]
  exact hx.trans h.hw.phase.setup.near

end PacketScale
end Damping.Clusters.Certified
