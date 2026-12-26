module

public import Unified.PacketInverseImprove
public import Unified.PacketInverseOrbit
public import Damping.SpectralPacketFollows

@[expose] public section

/-!
# Closing the retained node estimate for an actual solution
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

variable {d : PacketScale s U w} {x : PacketShot d c p (M+1)} {e : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "P₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B false
local notation "Q₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B true



open Kirchhoff.Unified.Stage.Bootstrap (pureWeight EdgeDrift evaluate)
open Kirchhoff.Weights.Inverse (NodeBound OutputComparison)
open Metric

variable {A V : ℝ} {t : s.TightPlan μ z A V}

local notation "q₀" => x.g.sourceParams x.path x.κ
local notation "O₀" => x.cl.report (x.g.response x.path x.κ)
local notation "w₀" => pureWeight x.cl.m s.a d.R V₁ x.cl.short x.cl.long x.cl.out

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Solved.tighten (h : x.Solved u B C e)
    (hw : d.AtPlan u B C) (ht : t.AtScale u d.R)
    (he : ∀ j, e j ≤ width K)
    (hq : ∀ e i, q₀ e i ∈ closedBall (β₁,E₁) (t.near u))
    (hy : NodeBound x.cl.m I (μ/4) w₀ (x.path.1 - x.target) (TightPlan.rough u))
    (hd : EdgeDrift q₀ w₀ V)
    (hout : ∀ l (i i' : x.cl.Time l), i'.val = i.val+1 →
      OutputComparison (UniformInverse.Profile.weight (μ/4) (Wiring.external I (x.cl.m.kind l)) i.val)
        (x.path.1 l i) (O₀ l i)
        ((signedCut s.P (x.cl.m.kind l)).F
          (q₀ l i,EdgeTypes.freq s.a 1 (18/5) (factors z) (x.cl.m.kind l)) i.val (x.path.1 l i))
        (w₀ l i.val * A)) :
    x.Follows u := by
  have hp := h.toValid.allowed he
  rw [x.short,x.long] at hp
  have hon := h.record.lines
  rw [h.target_eq] at hon hy
  refine ⟨fun l i => closedBall_subset_closedBall (min_le_left ..) (hq l i),?_⟩
  rw [h.target_eq]
  exact ht.improve (sys := x.g) (v := x.path) (w := x.κ)
    hw.hw hp x.fixed h.record.matches_path h.return_orbit h.close
    (x.cl.bandProducts_fixed e K x.transfer) hon hq hd hout hy

end PacketShot
end Damping.Clusters.Certified
