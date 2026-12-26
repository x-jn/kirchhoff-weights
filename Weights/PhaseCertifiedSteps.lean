module

public import Unified.TrialPlan

@[expose] public section

/-!
# From a signed finite correction to the common scalar hypothesis

The scale carries the forecast and the marker box. It remains to
correct each admissible proposal. No independent choice of the
numerical constants is made when passing to the iteration theorem.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {R : ℝ}

abbrev Plan.Good (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ) :=
  SignedHistory (R := R) (μ := μ) (l := s.d) (T := c.T)
    (S₀ := s.trialS R) (H₁ := s.trialH R) (idx := ω) (γ := γ)
    s.X (factors z) s.frame u.q (s.trialU R) K c.H c.d c.v u.ψ u.ν u.D

abbrev Plan.Correct (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ) :=
  History.Solver s.X K z u.levels u.θ u.α₀ u.ξ u.Z b.Z (b.N*b.N) c.cost (s.trialU R)
    u.q (closedBall (1/2000,1001/2000) s.δ)
    (Forecast.Native.physical s.m s.a 1 (18/5) ω R)
    (History.afterShot (u.Good R ω))

theorem Plan.AtScale.solver (h : u.AtScale R)
    (hs : ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      u.Correct R ω) : Atomic.SolverAt s μ K z s.d c.T R := by
  refine ⟨u.levels,u.θ,u.α₀,u.ξ,b.Z,b.N,u.Z,c.cost,u.q,h.phase,?_⟩
  intro ω hw
  have he := le_sub_iff_add_le.mpr u.secondary.endpoint
  exact h.data.data.continues (idx := ω) (H := c.H) (d := c.d) (ξ := c.v) (ψ := u.ψ)
    u.band.chosen.2.2.2.1 he h.phase hw (hs ω hw)

/-- The clock and transfer constants precede the choice of rate and
width. Only the period depends on the width at this point. -/
theorem finite_of_plans
    (h : ∀ {s : Certified γ φ} {c : ClockBounds s} {b : BandBounds c}
      {μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}, BandChoice b μ K z →
      ∃ u : Plan b μ K z, ∀ᶠ R : ℝ in atTop, u.AtScale R ∧
        ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
          u.Correct R ω) : Atomic.FiniteSteps γ φ := by
  intro s hs
  obtain ⟨c⟩ := s.clock_bounds
  obtain ⟨b⟩ := band_bounds c
  obtain ⟨μ,hμ⟩ := (b.choices hs).exists
  obtain ⟨K,hK⟩ := hμ.exists
  obtain ⟨z,hz⟩ := hK (2*K+6+1) (Nat.lt_succ_self _)
  obtain ⟨u,hr⟩ := h hz
  refine ⟨μ,hz.positive,K,2*K+6+1,inferInstance,z,hz.chosen,s.d,c.T,s.cuts.pos,c.time,?_⟩
  exact hr.mono fun _ hR => hR.1.solver hR.2

end Damping.Clusters.Certified
