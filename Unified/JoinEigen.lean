module

public import Unified.TrialCorrect
public import Weights.PhaseCertifiedOperator

@[expose] public section

/-! # Threshold for operators with relatively dense eigenfrequencies -/

noncomputable section
namespace Kirchhoff.Threshold
open Weights Weights.Phase.Atomic
open Damping Damping.Spectral
open Damping.Clusters.Certified (finite_steps)

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

theorem eigenfrequency_criterion
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  operator_iff hA hn hrel hγ hφ (fun _ _ _ _ _ _ => finite_steps _ _) hε

theorem eigenfrequency_zero
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A)) (hφ : IsWeight φ) :
    OperatorExample hA hn (fun _ => 0) φ 0 ↔ FiniteWeight φ :=
  zero_operator_iff hA hn hrel hφ (fun _ _ _ => finite_steps _ _)

end Kirchhoff.Threshold
