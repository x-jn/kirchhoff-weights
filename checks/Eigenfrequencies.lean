module

import Solution

noncomputable section
open Kirchhoff Kirchhoff.Threshold
open Weights Weights.Phase.Atomic
open Damping Damping.Spectral
open Damping.Clusters.Certified (finite_steps)

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

example
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  eigenfrequency_criterion hA hn hrel hγ hφ hε

example
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A)) (hφ : IsWeight φ) :
    OperatorExample hA hn (fun _ => 0) φ 0 ↔ FiniteWeight φ :=
  eigenfrequency_zero hA hn hrel hφ

#print axioms Kirchhoff.Threshold.eigenfrequency_criterion
#print axioms Kirchhoff.Threshold.eigenfrequency_zero
#print axioms Damping.Spectral.OperatorExample.concrete
