module

public import Unified.PacketInverseTight
public import Unified.PacketSamplePlan
public import Unified.PacketPastDriftCost
public import Weights.ClusterForecastCost
public import Damping.SparseConnection
public import Damping.SpectralPacketPlans
public import Damping.SpectralPacketSource
public import Damping.SpectralPacketEnergy
public import Damping.SpectralPacketPast
public import Unified.BridgeScale
public import Unified.PacketForecastReady

@[expose] public section

/-!
# Constants for a fixed packet schedule

The new-edge budget and the required angle are selected before the
scale. The passive rate may depend on the already chosen active
radii. No entry depends on the number of stages or the final scale.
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

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)


open Filter
open Weights.Cluster (packetDrift newCompact newGain)

abbrev ClockBounds.Tight (c : ClockBounds s) (μ : ℝ) (z : Param p) :=
  s.TightPlan μ z (packetNew s.A c.H c.T c.v)
    (packetDrift (Arcs.ceiling c.H) c.T s.A)

def BandBounds.demand (b : BandBounds c) (t : c.Tight μ z) : PacketDemand where
  D₁ := t.bound
  θ₁ := t.angle
  U₀ := newCompact c.H c.T b.Z
  C₀ := newGain c.H c.T c.m c.v s.A
  newRate := fun κ _ D _ q => Sparse.periodCost c.J c.sampleGain
    (Bootstrap.coarse s.a μ κ.leading D q.J s.J)
    (Stage.energyCap s.a κ.leading μ + 1)


structure Plan.PacketControl (u : Plan b μ K z) (t : c.Tight μ z) (C R : ℝ) : Prop where
  rates : u.Rates (b.demand t)
  past : u.Past C R
  forecast : u.ForecastAt R
  energy : u.EnergyAt R
  sample : u.SampleAt R
  source : u.SourceAt (t.near u) R
  tight : t.AtScale u R

theorem Plan.packet_control {t : c.Tight μ z} (hr : u.Rates (b.demand t)) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, u.PacketControl t C R := by
  have ht := t.at_scale (u := u) hr.dual (hr.small t.plan.positive)
  filter_upwards [u.past C,u.forecast_at,u.energy_at,u.sample_at,u.source_at (t.near_pos u),ht]
    with R hp hf he hs hx h
  exact ⟨hr,hp,hf,he,hs,hx,h⟩

end Damping.Clusters.Certified
