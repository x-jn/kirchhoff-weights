module

public import Unified.WaitSession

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

variable {γₐ : ℝ → ℝ} {Uₐ Sₐ Hₐ : ℕ → ℝ} {ϑₐ : ℝ}

abbrev Plan.RowGood (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ)
    (γₐ : ℝ → ℝ) (Uₐ : ℕ → ℝ) (Sₐ Hₐ : ℕ → ℝ) :=
  SignedHistory (R := R) (μ := μ) (l := s.d) (T := c.T)
    (S₀ := Sₐ) (H₁ := Hₐ) (idx := ω) (γ := γₐ)
    s.X (factors z) s.frame u.q Uₐ K c.H c.d c.v u.ψ u.ν u.D

abbrev Plan.RowCorrect (u : Plan b μ K z) (R : ℝ) (ω : Label → ℝ)
    (γₐ : ℝ → ℝ) (Uₐ : ℕ → ℝ) (Sₐ Hₐ : ℕ → ℝ) :=
  History.Solver s.X K z u.levels u.θ u.α₀ u.ξ u.Z b.Z (b.N*b.N) c.cost Uₐ
    u.q (closedBall (1/2000,1001/2000) s.δ)
    (Forecast.Native.physical s.m s.a 1 (18/5) ω R)
    (History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ))

theorem Plan.Row.solver (h : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ)
    (hs : ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      u.RowCorrect R ω γₐ Uₐ Sₐ Hₐ) : Atomic.ArbitrarySolverAt s μ K z s.d c.T R γₐ Uₐ Sₐ Hₐ := by
  refine ⟨u.levels,u.θ,u.α₀,u.ξ,b.Z,b.N,u.Z,c.cost,u.q,h.phase,?_⟩
  intro ω hw
  have he := le_sub_iff_add_le.mpr u.secondary.endpoint
  exact h.data.data.continues (idx := ω) (H := c.H) (d := c.d) (ξ := c.v) (ψ := u.ψ)
    u.band.chosen.2.2.2.1 he h.phase hw (hs ω hw)

end Damping.Clusters.Certified
