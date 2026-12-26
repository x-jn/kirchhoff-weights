module

public import Unified.TrialCorrect
public import Weights.PhaseStringLoss
public import Weights.PhaseCertifiedOperator
public import Weights.GlobalLimitSmoothDC

@[expose] public section

/-! # String counterexamples and relatively dense eigenfrequencies -/

noncomputable section
open Kirchhoff Kirchhoff.Weights Set Filter MeasureTheory
open Damping.Clusters.Certified (finite_steps)
open scoped Topology

namespace Damping

variable {γ φ : ℝ → ℝ}

theorem sparse_prefixes (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) :
    ∃ Q : Terminal.Approximation (1/2000) (1001/2000) γ, Q.SparseBound φ :=
  (finite_steps γ φ).sparse hγ hφ hfin

theorem negative_case (γ φ : ℝ → ℝ) : NegativeCase γ φ :=
  fun hγ hφ hfin => ((finite_steps γ φ).counterexample hγ hφ hfin).1

theorem physical_counterexample (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) : String.PhysicalBreakdown γ φ :=
  ((finite_steps γ φ).counterexample hγ hφ hfin).2

theorem short_strong_string (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ,
      ∃ S : Q.Trajectory, S.StrongConclusion φ ∧ S.time < τ ∧
        4 * (∫ s in Ico 0 S.time, String.spatialPower γ S.field s) < ε :=
  (finite_steps γ φ).small hγ hφ hfin hτ hε

end Damping

namespace Kirchhoff.Weights

variable {φ : ℝ → ℝ}

theorem finite_direction : FiniteDirection :=
  fun φ hw hf => (finite_steps (fun _ => 0) φ).breakdown hw hf

theorem short_string (hw : IsWeight φ) (hφ : FiniteWeight φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      AllData φ (w 0) (velocity w 0) ∧ SmoothSolution w T (w 0) (velocity w 0) ∧
      (∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      (∀ t ∈ Ico 0 T, doubledEnergy w t = 2002000) ∧
      (∀ R : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) ∧
        1001/2 ≤ ∑ n ∈ F, ((freq n * coeff (w t) n)^2 + coeff (velocity w t) n ^ 2)) ∧
      NoStrongTrace w T ∧
      ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1/2+σ) (w t) + normSq σ (velocity w t)) (𝓝[<] T) atTop :=
  (finite_steps (fun _ => 0) φ).short_string hw hφ hτ

theorem breakdown_iff_finite (hφ : IsWeight φ) : Breakdown φ ↔ FiniteWeight φ :=
  ⟨fun h => h.finite hφ,finite_direction φ hφ⟩

theorem global_iff_divergent (hφ : IsWeight φ) :
    (∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) → GlobalString f g) ↔ ¬ FiniteWeight φ :=
  global_iff_divergent_of_finiteDirection finite_direction hφ

theorem dc_global_iff {M : ℕ → ℝ} (hM : DCSequence M) :
    QuasiAnalytic M ↔ (∀ f g, Roumieu M f → Roumieu M g → GlobalString f g) :=
  dc_global_iff_of_finiteDirection finite_direction hM

theorem dc_breakdown_iff {M : ℕ → ℝ} (hM : DCSequence M) :
    BeurlingBreakdown M ↔ ¬ QuasiAnalytic M :=
  dc_breakdown_iff_of_finiteDirection finite_direction hM

end Kirchhoff.Weights
