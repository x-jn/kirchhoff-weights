module

public import Unified.PacketBandsSolved
public import Unified.TrialClosure

@[expose] public section

/-! # Accuracy retained from a solved finite set of packet equations -/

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
namespace PacketShot

variable {d : PacketScale s U w}

def Follows (x : PacketShot d c p M) (u : Plan b μ K z) : Prop :=
  (∀ j i, x.g.sourceParams x.path x.κ j i ∈ closedBall (β₁,E₁) (u.ν/2)) ∧
  NodeBound x.cl.m I (μ/4) (pureWeight x.cl.m s.a d.R (s.trialU d.R) x.cl.short x.cl.long x.cl.out)
    (x.path.1 - x.target) u.D

end PacketShot
end Damping.Clusters.Certified
