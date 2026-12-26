module

public import Unified.TrialBandBounds
public import Unified.TrialContinue
public import Unified.StageChoice
public import Unified.ForecastTimer
public import Damping.SparseConnection
public import Damping.SparseScope
public import Damping.SparseTests
public import Weights.PhaseCertified
public import Weights.PhaseDamped

@[expose] public section

/-! # Constants of the physical iteration -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

def BandBounds.drift (b : BandBounds c) :=
  max 0 (max (Bootstrap.variation s.a (1/2000) (1001/2000) s.A c.T)
    (Forecast.drift (1/2000) b.Z))

def ClockBounds.cost (c : ClockBounds s) :=
  Bootstrap.costFactor s.a (1/2000) (1001/2000) s.A c.T

/-- All choices made at the fixed band width. -/
structure Plan (b : BandBounds c) (μ : ℝ) (K : ℕ) {p : ℕ} [NeZero p] (z : Param p) where
  band : BandChoice b μ K z
  C : ℝ
  η : ℝ
  δ : ℝ
  r : ℝ
  ε : ℝ
  κₜ : ℝ
  κ : Loss.Compact
  j : Loss.Input
  q : Passive.Constants
  levels : Select.Levels
  θ : ℝ
  α₀ : ℝ
  ξ : ℝ
  D : ℝ
  ψ : ℝ
  ν : ℝ
  Z : ℝ
  radii : Radii
  primary : Loss.Primary κ s.a c.H c.T c.m c.v b.Z s.J η C
  secondary : Loss.Secondary κ j q s.a c.H c.T c.m c.v s.J C μ q.J s.J
    (max s.A s.L) levels.G levels.c (Transfer.pastConst (2*b.Z) s.a s.L⁻¹) 0 K
  fits : radii.Fits s.P (factors z) s.frame μ s.J s.d c.H c.T c.d c.v 1 ψ D
    κ.leading b.drift q.J ν
  accuracy : 1 ≤ D
  angle : 0 < θ
  gap : 0 < α₀
  margin : 0 < ξ
  close : ξ ≤ ν/2
  timer : ξ ≤ δ
  neighborhood : δ ≤ s.δ
  reference : r ≤ s.r
  inner : ν ≤ r
  outer : r ≤ s.δ
  window : c.J * r ≤ c.d/4
  tiny : Transfer.Modal.Tiny c.H c.T c.J (c.H⁻¹*s.δ/2) s.δ c.d κₜ
  unit : ε ∈ Set.Icc 0 1
  amplitude : c.H*ε ≤ 1
  boost : Arcs.boost c.H c.T * (Arcs.ceiling c.H * ε) ≤ 1
  budget : stepCost s.a b.Z (max s.A s.L) (q.C*q.F)
    (Sparse.periodCost c.J b.Y (Bootstrap.coarse s.a μ κ.leading D q.J s.J)
      (energyCap s.a κ.leading μ + 1)) K ≤ Z

variable {R : ℝ} {u : Plan b μ K z}

structure Plan.AtScale (u : Plan b μ K z) (R : ℝ) : Prop where
  positive : 1 ≤ R
  small : 1 / R ≤ s.δ
  data : u.radii.Works s.X (factors z) s.frame R μ s.A c.T u.ν u.D s.J b.drift u.κₜ
    u.κ.leading u.θ u.ψ u.q K (width K) (s.trialU R) (s.trialS R) (s.trialH R)
  phase : s.KnownAt b.Z b.N μ K z u.levels u.θ u.α₀ u.ξ u.Z c.cost u.q R
  timer : Forecast.Native.TimerAt s.X s.δ μ c.d u.δ u.η 1 R
  growth : ∀ j, s.trialS R (j+1) ≤ s.a^s.θ * s.trialS R j
  fourth : Sparse.FourthBound s.a R (μ/4) u.ε (s.trialS R)
  energy : EnergyReady s.a R (μ/4) (s.trialU R) (s.trialS R) (s.trialH R) K (width K)
    (u.κ.secondary u.j s.a μ) u.κ.recent
  moments : Loss.Moments s.a R (μ/4) u.j.L (s.trialS R)
  transfer : Transfer.Budget s.a R (μ/4) (max s.A s.L) c.H c.T (c.H⁻¹*s.δ/2)
    c.J b.Y b.Z (Real.exp (-s.δ)) u.κₜ (s.trialU R) (s.trialS R) (s.trialH R) (width K)
  frequencies : ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
    Sparse.FrequencyBox s.a R (1/2000) s.A s.L c.H ω γ (s.trialU R) (s.trialS R) (s.trialH R)

end Damping.Clusters.Certified
