module

public import Unified.BridgeStep

@[expose] public section

/-! # A finite-dimensional shooting plan on every family of spectral intervals -/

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

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)

open Filter
open scoped Topology

theorem packet_plans (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (w : Y → ℝ) (γ φ : ℝ → ℝ) :
    PacketPlans U w γ φ := by
  apply PacketPlans.of_proposals
  intro s c b μ K p hp z ψ u hz _ B C
  have hα := div_pos u.band.positive (show (0:ℝ) < 4 by norm_num)
  have harcs := s.trial_family.arc_scale hα (zero_le_one.trans s.cap)
    (zero_le_one.trans c.large.le) c.time.le u.fits.uniform.radius.pos
  filter_upwards [u.packetNew C,harcs] with R hn har d hr hw ha M e T g h hm
  subst R
  exact h.proposal hw ha hn har hz hm

end Damping.Clusters.Certified
