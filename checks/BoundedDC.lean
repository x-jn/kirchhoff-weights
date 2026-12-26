module

import Solution

noncomputable section
open Set Filter MeasureTheory Kirchhoff Kirchhoff.Weights Kirchhoff.Threshold.Zero
open scoped Topology
open Damping

variable {M : ℕ → ℝ} {γ : ℝ → ℝ} {G τ ε : ℝ}

example (hM : DCSequence M) (hγ : RegularDamping γ)
    (hb : ∀ x ≥ 1, γ x ≤ G) :
    QuasiAnalytic M ↔ ∀ f g, Roumieu M f → Roumieu M g → Powers.DirichletSolution γ f g :=
  Damping.Carleman.quasiAnalytic_iff_global hM hγ hb

example (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hn : ¬ QuasiAnalytic M) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      Beurling M (w 0) ∧ Beurling M (velocity w 0) ∧
      Damping.String.Classical γ w T (w 0) (velocity w 0) ∧
      (∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      NoStrongTrace w T ∧
      (∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1/2+σ) (w t) + normSq σ (velocity w t)) (𝓝[<] T) atTop) ∧
      IntegrableOn (Damping.String.spatialPower γ w) (Ico 0 T) ∧
      4 * (∫ s in Ico 0 T, Damping.String.spatialPower γ w s) < ε ∧
      (∃ u v, Damping.String.Solves γ (Ico 0 T) (data (w 0)) (data (velocity w 0)) u v ∧
        w = Damping.String.wave u ∧ ∀ t ∈ Ico 0 T, ∀ n,
          coeff (w t) n = u t (n+1) ∧ coeff (velocity w t) n = v t (n+1)) ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
        ¬ ∃ u v, Damping.String.Solves γ J (data (w 0)) (data (velocity w 0)) u v :=
  Damping.Carleman.breakdown hM hγ hb hn hτ hε

#print axioms Damping.Carleman.criterion_bounds
#print axioms Damping.Carleman.criterion_top_iff
#print axioms Damping.Carleman.global_wave
#print axioms Damping.Carleman.globallySolvable
#print axioms Damping.Carleman.short_strong
#print axioms Damping.Carleman.breakdown
#print axioms Damping.Carleman.quasiAnalytic_iff_global
#print axioms Damping.Carleman.quasiAnalytic_iff_spectral
#print axioms Damping.Carleman.constant_iff
