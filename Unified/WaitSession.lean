module

public import Unified.TrialPlan
public import Weights.PhaseArbitrary

@[expose] public section

/-! # Estimates at one scale for a specified damping law and three waiting arrays -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

structure Plan.Row (u : Plan b μ K z) (R ϑₐ : ℝ) (γₐ : ℝ → ℝ) (Uₐ Sₐ Hₐ : ℕ → ℝ) : Prop where
  positive : 1 ≤ R
  small : 1 / R ≤ s.δ
  data : u.radii.Works s.X (factors z) s.frame R μ s.A c.T u.ν u.D s.J b.drift u.κₜ
    u.κ.leading u.θ u.ψ u.q K (width K) Uₐ Sₐ Hₐ
  phase : Select.Known s.X K z u.levels u.θ μ u.α₀ u.ξ (μ/4) 1 u.Z R Uₐ Sₐ Hₐ
    s.A s.L b.Z b.N c.cost u.q s.δ s.J γₐ
  timer : Forecast.Native.TimerAt s.X s.δ μ c.d u.δ u.η 1 R
  growth : ∀ j, Sₐ (j+1) ≤ s.a^ϑₐ * Sₐ j
  fourth : Sparse.FourthBound s.a R (μ/4) u.ε Sₐ
  energy : EnergyReady s.a R (μ/4) Uₐ Sₐ Hₐ K (width K)
    (u.κ.secondary u.j s.a μ) u.κ.recent
  moments : Loss.Moments s.a R (μ/4) u.j.L Sₐ
  transfer : Transfer.Budget s.a R (μ/4) (max s.A s.L) c.H c.T (c.H⁻¹*s.δ/2)
    c.J b.Y b.Z (Real.exp (-s.δ)) u.κₜ Uₐ Sₐ Hₐ (width K)
  frequencies : ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
    Sparse.FrequencyBox s.a R (1/2000) s.A s.L c.H ω γₐ Uₐ Sₐ Hₐ
  exponent : ϑₐ < 1
  sufficient : Transfer.Width s.a s.L⁻¹ (max s.A s.L) b.Z (Real.exp (-s.δ)) ϑₐ (μ/4) K

theorem Plan.AtScale.row {u : Plan b μ K z} {R : ℝ} (h : u.AtScale R) :
    u.Row R s.θ γ (s.trialU R) (s.trialS R) (s.trialH R) :=
  ⟨h.positive,h.small,h.data,h.phase,h.timer,h.growth,h.fourth,h.energy,
    h.moments,h.transfer,h.frequencies,s.exponent,u.band.width⟩

end Damping.Clusters.Certified
