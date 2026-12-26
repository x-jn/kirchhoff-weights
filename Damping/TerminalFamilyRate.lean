module

public import Damping.TerminalFamilyTransfer
public import Damping.TerminalFamilyLoss
public import Damping.SpectralLoss

@[expose] public section

/-!
# Equality of dissipation rates in physical and spectral coordinates

One and the same damping vector works in every representation of the
Dirichlet Laplacian. This identifies the spectral integral with the
series of squared Fourier derivatives, including the initial time.
-/

noncomputable section
namespace Damping.String.StrongWave

open Kirchhoff Kirchhoff.Unified.Stage.WaitFamily Damping.Terminal Damping.Spectral
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {F : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}
    {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {U V W D : OperatorPath} {t T : ℝ}
    (h : StrongWave g u T U V W D)

include h

theorem damping_in_model (hF : Represents (Friction.powerOperator 1) F ξ)
    (ht : t ∈ Ico 0 T) {q : ℝ} (hq : 0 ≤ q) :
    Multiplies F (g ∘ ξ) (V t q) (D t q) := by
  have hs : Multiplies sineModel (sineRestriction g ∘ freq) (V t q) (D t q) := by
    apply Measure.ae_count_iff.mpr
    intro n
    rw [Function.comp_apply,sineRestriction_freq,sineModel_apply,sineModel_apply,smul_eq_mul]
    exact h.multiplier t ht q hq n
  have hr := (sineModel_represents.multiplies_iff hF (Friction.powerOperator_selfAdjoint 1)
    laplacian_nonnegative (measurable_sineRestriction g)).mp hs
  filter_upwards [hr,sine_support hF (V t q)] with y hy hv
  by_cases he : ξ y ∈ range freq
  · simpa only [Function.comp_apply,sineRestriction,indicator_of_mem he] using hy
  simpa only [hv he,smul_zero] using hy

theorem power_eq_inner (ht : t ∈ Ico 0 T) :
    power g u t = ⟪D t 0,V t 0⟫ := by
  have he : ⇑(sineModel (V t 0)) =ᵐ[Measure.count] coeff (velocity u t) := by
    apply Measure.ae_count_iff.mpr
    intro n
    exact (transformed V t n).trans
      ((congrFun (h.fourier ht).2.symm (n+1)).trans (sineCoefficient_succ _ _))
  obtain ⟨hi,hp⟩ := (h.damping_in_model sineModel_represents ht le_rfl).rate he
  rw [integral_countable hi] at hp
  simpa only [power,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    Real.norm_eq_abs,sq_abs,Function.comp_apply] using hp

theorem rate_in_model (hF : Represents (Friction.powerOperator 1) F ξ)
    (ht : t ∈ Ico 0 T) :
    Integrable (fun y => g (ξ y) * ‖F (V t 0) y‖^2) ν ∧
    (∫ y, g (ξ y) * ‖F (V t 0) y‖^2 ∂ν) = power g u t := by
  rw [h.power_eq_inner ht]
  exact (h.damping_in_model hF ht le_rfl).rate EventuallyEq.rfl

end Damping.String.StrongWave
