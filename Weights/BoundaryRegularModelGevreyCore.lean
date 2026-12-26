module

public import Weights.DomainPower
public import Damping.LogWeightsSpectral

@[expose] public section

/-!
# One logarithmic spectral moment gives every supercritical Gevrey radius

This argument applies to arbitrary real Hilbert-space operators, including
continuous spectrum. The spectral variable is the frequency of the square
root, so exp(r A^(1/(2s))) has multiplier exp(r λ^(1/s)).
-/

noncomputable section
namespace Kirchhoff.Weights

open Set MeasureTheory Filter Damping Real
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {σ s r : ℝ} {x y : E}

theorem gevrey_of_log_moment (hσ : σ ≤ 1/4)
    (h : (∫⁻ t, ENNReal.ofReal (exp (LogWeights.weight σ t) * t)
      ∂frequencyMeasure hA hn x) < ⊤)
    (hs : 1 / (1 - 2 * σ) < s) (hr : 0 < r) :
    ∃ y, HasFrequencyValue hA hn (fun t => exp (r * t ^ (1 / s))) x y := by
  let ν := frequencyMeasure hA hn x
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν] (fun t => exp (LogWeights.weight σ t) * t) :=
    (frequencyMeasure_nonneg hA hn x).mono fun _ ht => mul_nonneg (exp_pos _).le ht
  have hm : Measurable (fun t => exp (LogWeights.weight σ t) * t) := by
    unfold LogWeights.weight
    fun_prop
  have hi : Integrable (fun t => exp (LogWeights.weight σ t) * t) ν :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr h⟩
  have hh : IntegrableOn (fun t => exp (LogWeights.weight σ t) * t * 1)
      {t : ℝ | 1 ≤ t} ν := by
    simpa only [mul_one] using hi.integrableOn (s := {t : ℝ | 1 ≤ t})
  have ha := LogWeights.supercritical_integrable hσ measurable_id'
    (frequencyMeasure_nonneg hA hn x) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun _ => zero_le_one) hh hs hr
  have hw : Measurable (fun t : ℝ => exp (r * t ^ (1/s))) :=
    by fun_prop
  rw [hasFrequencyValue_iff_memLp hA hn x hw,memLp_two_iff_integrable_sq hw.aestronglyMeasurable]
  apply ha.congr
  filter_upwards with t
  rw [mul_one,sq,← exp_add,show 2 * r * t ^ (1/s) = r * t ^ (1/s) + r * t ^ (1/s) by ring]

theorem gevrey_pair_of_log_moment (hσ : σ ≤ 1/4)
    (h : (∫⁻ t, ENNReal.ofReal (exp (LogWeights.weight σ t) * t)
      ∂(frequencyMeasure hA hn x + frequencyMeasure hA hn y)) < ⊤)
    (s : ℝ) (hs : 1 / (1 - 2 * σ) < s) (r : ℝ) (hr : 0 < r) :
    (∃ z, HasFrequencyValue hA hn (fun t => exp (r * t ^ (1/s))) x z) ∧
      ∃ z, HasFrequencyValue hA hn (fun t => exp (r * t ^ (1/s))) y z := by
  rw [lintegral_add_measure,ENNReal.add_lt_top] at h
  exact ⟨gevrey_of_log_moment hσ h.1 hs hr,gevrey_of_log_moment hσ h.2 hs hr⟩

end Kirchhoff.Weights
