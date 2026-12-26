module

public import Unified.BridgeBudget
public import Unified.BridgePrior
public import Unified.PacketInverseBudget

@[expose] public section

/-! # From a uniform family of spectral corrections to the operator construction -/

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

/-- Both clocks share the large-scale constraints for every length. -/
def Plan.Proposals (u : Plan b μ K z) (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (w : Y → ℝ)
    (t : c.Tight μ z) : Prop :=
  ∀ B C : ℝ, ∀ᶠ R : ℝ in atTop,
    ∀ d : PacketScale s U w, d.R = R → d.AtPlan u B C → u.PacketControl t C d.R →
    ∀ {M : ℕ} {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PacketScale.PastData d K M},
      d.Prior u B C e T g → d.Model u M g.state →
        d.AtProposal u B C (fun _ _ x => x.Follows u) M e T g.state

theorem Plan.Proposals.realizes {t : c.Tight μ z}
    (h : u.Proposals U w t) (hr : u.Rates (b.demand t)) : u.Realizes U w := by
  let B := max (1/2000+c.H+1) c.T
  let C := max (s.A+4) (2*c.H)
  refine Plan.Realizes.of_shots (B := B) (C := C) (le_max_left ..) (le_max_right ..)
    (le_max_left ..) (le_max_right ..) ?_
  filter_upwards [h B C, Plan.packet_control hr C] with R hf hc d hd hw
  subst R
  exact hw.of_prior hc.forecast (hf d rfl hw hc)

theorem PacketPlans.of_proposals
    (h : ∀ {s : Certified γ φ} {c : ClockBounds s}
      {b : BandBounds c} {μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}
      (t : c.Tight μ z) (u : Plan b μ K z),
      Weights.Cluster.packetDrift (Arcs.ceiling c.H) c.T s.A ≤ b.Z →
      u.Rates (b.demand t) → u.Proposals U w t) :
    PacketPlans U w γ φ := by
  intro s _ c
  refine ⟨fun _ _ => Weights.Cluster.packetDrift (Arcs.ceiling c.H) c.T s.A,fun b hb => ?_⟩
  filter_upwards with μ
  filter_upwards with K
  filter_upwards with p hp z hz
  obtain ⟨t⟩ := hz.tight_output (Weights.Cluster.packetDrift (Arcs.ceiling c.H) c.T s.A)
  exact ⟨b.demand t,fun u hu => (h t u hb hu).realizes hu⟩

end Damping.Clusters.Certified
