module

public import Damping.SpectralOutcome
public import Damping.DichotomyIntrinsic
public import Damping.PowersReductions
public import Unified.Criterion

@[expose] public section

/-!
# Necessary condition for the operator example

This direction uses the intrinsic global theorem alone. Neither
relative density nor any construction of a cascade is required.
At zero damping the loss bound can be replaced by zero.
-/

noncomputable section
namespace Damping.Spectral.OperatorExample

open MeasureTheory Set
open scoped InnerProductSpace
open Kirchhoff.Threshold

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A} {ε : ℝ}

theorem criterion_lt_top (h : OperatorExample hA hn γ φ ε)
    (hγ : RegularDamping γ) (hφ : Weight φ) : Waits.criterion γ φ < ⊤ := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,_,_,_,_,hsol⟩ := h
  have h₁ := hd 1 one_pos 1 one_pos
  have h₃ := hd 1 one_pos (↑(3:ℕ)) (by norm_num)
  simp only [Real.rpow_one,lintegral_add_measure,ENNReal.add_lt_top] at h₁
  simp only [Real.rpow_natCast,lintegral_add_measure,ENNReal.add_lt_top] at h₃
  have hp' : ∀ᵐ x ∂intrinsicMeasure hA hn (P 0), x ∈ Ici (1:ℝ) := hp
  have hq' : ∀ᵐ x ∂intrinsicMeasure hA hn (Q 0), x ∈ Ici (1:ℝ) := hq
  refine lt_top_iff_ne_top.mpr (fun hI => ?_)
  obtain ⟨s,μ,_,U,hU⟩ := representation_grid hA hn
  obtain ⟨R,S,hRS,_⟩ := hU.solvable_of_intrinsic_integral (p := P 0) (q := Q 0)
    hA hn hγ hφ hI Powers.string_law ⟨1,one_pos,by
      rw [Measure.restrict_eq_self_of_ae_mem hp',Measure.restrict_eq_self_of_ae_mem hq']
      exact ENNReal.add_lt_top.mpr ⟨h₃.1,h₁.2⟩⟩
  exact (hsol _ _ U _ hU).2.2.2.2.1 (Ici 0) ordConnected_Ici hT.le ⟨R,S,hRS⟩

theorem finite_profile (h : OperatorExample hA hn γ φ ε)
    (hγ : RegularDamping γ) (hφ : Kirchhoff.Weights.IsWeight φ) :
    Kirchhoff.Weights.FiniteWeight (profile γ φ) :=
  (finite_iff hγ hφ).mp (h.criterion_lt_top hγ (weight_iff.mpr hφ))

theorem zero_weight (h : OperatorExample hA hn (fun _ => 0) φ ε)
    (hφ : Kirchhoff.Weights.IsWeight φ) : Kirchhoff.Weights.FiniteWeight φ := by
  simpa only [profile_zero] using h.finite_profile zero_regular hφ

theorem zero_loss (h : OperatorExample hA hn (fun _ => 0) φ ε) :
    OperatorExample hA hn (fun _ => 0) φ 0 := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,_,hsol⟩ := h
  refine ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,?_,hsol⟩
  obtain ⟨s,μ,_,U,hU⟩ := representation_grid hA hn
  have hz : (fun t => ⟪D t,Q t⟫_ℝ) =ᵐ[volume.restrict (Ico 0 T)] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [← ((hsol _ _ U _ hU).1 t ht).2.2]
    simp
  rw [integral_congr_ae hz]
  simp

end Damping.Spectral.OperatorExample
