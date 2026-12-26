module

public import Weights.PhaseCertified
public import Weights.PhaseSpectralSolver
public import Weights.PhaseSpectralDilation
public import Damping.SpectralThreshold

@[expose] public section

/-!
# Intrinsic examples on relatively dense eigenfrequency families

The finite correction hypothesis contains neither a spectral model nor
a limiting trajectory. The arbitrary-scale selection and the original
operator conclusion use the same physical loss allowance.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Damping Damping.Spectral Damping.Clusters
open Kirchhoff.Threshold

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

theorem FiniteSteps.example (h : FiniteSteps γ φ)
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hc : Covered A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,hs⟩ := Certified.exists_available hγ hφ hfin
  obtain ⟨μ,hμ,K,p,hp,z,hz,d,T,hd,hT,hR⟩ := h s hs
  exact example_of_solver hA hn hc hγ hφ hfin (by norm_num) (by norm_num) (by positivity)
    hμ hd hT s.cap (zero_lt_one.trans_le (le_max_left _ _)) s.offset s.shift
    s.schedule s.windows hz.chosen (solvers hR) hε

theorem operator_of_solver
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
      Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
      FiniteSteps (Dilation.drag b γ) (Dilation.test b φ)) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε := by
  apply Atomic.normalize_example hA hn hrel hγ hφ hfin
  intro b hb hb' hg hw hi B hB hm hc
  exact (h b hb hb' hg hw hi).example hB hm hc hg hw hi hε

theorem operator_iff
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A))
    (hγ : RegularDamping γ) (hφ : Weight φ)
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
      Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
      FiniteSteps (Dilation.drag b γ) (Dilation.test b φ)) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  ⟨fun hs => hs.criterion_lt_top hγ hφ,fun he => operator_of_solver hA hn hrel hγ hφ he h hε⟩

theorem zero_operator_iff
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A)) (hφ : IsWeight φ)
    (h : ∀ ψ, IsWeight ψ → FiniteWeight ψ → FiniteSteps (fun _ => 0) ψ) :
    OperatorExample hA hn (fun _ => 0) φ 0 ↔ FiniteWeight φ := by
  refine ⟨fun hs => hs.zero_weight hφ,?_⟩
  intro hf
  have hi : Waits.criterion (fun _ => 0) φ < ⊤ :=
    (finite_iff zero_regular hφ).mpr (by rwa [profile_zero])
  refine (operator_of_solver hA hn hrel zero_regular (weight_iff.mpr hφ) hi ?_ one_pos).zero_loss
  intro b _ _ _ hw he
  have hz : Dilation.drag b (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [Dilation.drag]
  rw [hz] at he ⊢
  exact h _ (weight_iff.mp hw) (by rwa [converges_iff_profile,profile_zero] at he)

end Kirchhoff.Weights.Phase.Atomic
