module

public import Unified.BridgePlans
public import Damping.SpectralCommon
public import Unified.Criterion

@[expose] public section

/-!
# The sharp operator criterion

The frequency support may be continuous. Every witness in the
finite case is produced from a single real solution, independently
of the exponent, polynomial moment or spectral representation.
-/

noncomputable section
namespace Damping.Spectral
open Kirchhoff.Weights
open Kirchhoff.Threshold
open Damping.Clusters.Certified (packet_plans)

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε : ℝ}

theorem operator_blowup (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤) :
    ∀ ε : ℝ, 0 < ε → OperatorExample hA hn γ φ ε := by
  apply operator_of_plans hA hn hrel hγ hφ hfin
  intro Y hY ν U w hU b hb hb' hg hw hi
  exact packet_plans U _ _ _

theorem operator_criterion (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε ↔ Waits.criterion γ φ < ⊤ :=
  ⟨fun h => h.criterion_lt_top hγ hφ,
    fun h => operator_blowup hA hn hrel hγ hφ h ε hε⟩

/-- Zero damping has exactly zero loss, including on continuous spectrum. -/
theorem operator_undamped (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hφ : IsWeight φ) :
    OperatorExample hA hn (fun _ => 0) φ 0 ↔ FiniteWeight φ := by
  refine ⟨fun h => h.zero_weight hφ,?_⟩
  intro hf
  have hi : Waits.criterion (fun _ => 0) φ < ⊤ :=
    (finite_iff zero_regular hφ).mpr (by rwa [profile_zero])
  exact (operator_blowup hA hn hrel zero_regular (weight_iff.mpr hφ) hi 1 one_pos).zero_loss

open MeasureTheory Set

/-- The projection, all weighted moments, energy law, graph equation
and terminal behavior are simultaneous for one pair of real curves. -/
theorem common_operator_iff (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hγ : RegularDamping γ)
    (hφ : IsWeight φ) (hε : 0 < ε) :
    (∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D) ↔
      integral γ φ < ⊤ :=
  (operatorExample_iff_common hγ).symm.trans
    (operator_criterion hA hn hrel hγ (weight_iff.mpr hφ) hε)

theorem common_undamped_iff (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (frequencySpectrum A)) (hφ : IsWeight φ) :
    (∃ T : ℝ, ∃ P Q L D : ℝ → H,
      CommonOutcome hA hn (fun _ => 0) φ 0 T P Q L D) ↔
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤ :=
  (operatorExample_iff_common zero_regular).symm.trans
    ((operator_undamped hA hn hrel hφ).trans (zero_finite_iff hφ).symm)

end Damping.Spectral
