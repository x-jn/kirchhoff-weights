module

import Solution

noncomputable section
open Damping.Clusters Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

example {γ φ : ℝ → ℝ} (s : Certified γ φ) (hs : s.Available) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K p : ℕ, ∃ _hp : NeZero p, ∃ z : Param p,
      s.Selected μ K z ∧ ∃ d T : ℝ, 0 < d ∧ 0 < T ∧
        ∀ᶠ R : ℝ in atTop, Atomic.SolverAt s μ K z d T R :=
  finite_steps γ φ s hs

example {γ φ : ℝ → ℝ} (hγ : Damping.RegularDamping γ)
    (hφ : Damping.Weight φ) (hf : Damping.Converges γ φ) :
    ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ, Q.SparseBound φ :=
  Damping.sparse_prefixes hγ hφ hf

#print axioms Damping.Transfer.Undamped.old_modes
#print axioms Kirchhoff.Threshold.uniform_estimates
#print axioms Kirchhoff.Threshold.uniform_estimates_zero
#print axioms Damping.Clusters.Certified.ClockBounds.open_trial
#print axioms Damping.Clusters.Certified.BandChoice.allocate
#print axioms Damping.Clusters.Certified.Plan.AtScale.survey
#print axioms Damping.Clusters.Certified.Plan.AtScale.hold
#print axioms Damping.Clusters.Certified.Plan.AtScale.readings
#print axioms Damping.Clusters.Certified.Plan.AtScale.flights
#print axioms Damping.Clusters.Certified.Plan.AtScale.first_correct
#print axioms Damping.Clusters.Certified.Plan.AtScale.subsequent_correct
#print axioms Damping.Clusters.Certified.Plan.AtScale.correct
#print axioms Damping.Clusters.Certified.Plan.AtScale.solver
#print axioms Damping.Clusters.Certified.finite_steps
#print axioms Damping.sparse_prefixes
