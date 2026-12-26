module

public import Damping.ClustersProjection
public import Damping.LogWeightsDomains
public import Damping.Statement

@[expose] public section

/-!
# Weighted moments in the multiplication model

A monotone weight only has to be measurable on the high spectrum.
This comparison works with arbitrary real exponents without assigning
values to the weight below one.
-/

noncomputable section
namespace Damping.Sparse

open Set MeasureTheory Damping.Clusters
open scoped ENNReal

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {x u v : E} {φ : ℝ → ℝ} {Θ q : ℝ}

theorem integrable_of_moment (hω : Measurable ω) (hφ : Weight φ)
    (hm : (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
      ∂spectralMeasure U ω x) < ∞) :
    IntegrableOn (fun y => Real.exp (Θ * φ (ω y)) * ω y ^ q * ‖U x y‖ ^ 2)
      {y | 1 ≤ ω y} ν := by
  let W := (Ici (1 : ℝ)).indicator (fun t => Real.exp (Θ * φ (max 1 t)) * t ^ q)
  have hmon : Monotone (fun t : ℝ => φ (max 1 t)) := fun _ _ h =>
    hφ.1 (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max le_rfl h)
  have hpow : Measurable (fun t : ℝ => t ^ q) := measurable_id.pow_const q
  have hW : Measurable W :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hmon.measurable)).mul
      hpow).indicator measurableSet_Ici
  have he (w : ℝ) (hw : 1 ≤ w) : W w = Real.exp (Θ * φ w) * w ^ q := by
    simp only [W, indicator_of_mem (show w ∈ Ici (1:ℝ) from hw), max_eq_right hw]
  have hw0 (w : ℝ) : 0 ≤ W w := by
    by_cases hw : 1 ≤ w
    · rw [he w hw]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans hw) _)
    exact (indicator_of_notMem (show w ∉ Ici (1:ℝ) from hw) _).symm.le
  have hw : (∫⁻ w, ENNReal.ofReal (W w) ∂spectralMeasure U ω x) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hm
    by_cases h : 1 ≤ w
    · rw [he w h]
    simp only [W, indicator_of_notMem (show w ∉ Ici (1:ℝ) from h), ENNReal.ofReal_zero,
      zero_le]
  rw [moment_spectralMeasure U ω hω x hW.ennreal_ofReal] at hw
  have hi : Integrable (fun y => (U x y)^2 * W (ω y)) ν := by
    refine ⟨((Lp.aestronglyMeasurable _).pow 2).mul
      (hW.comp hω).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (fun y => mul_nonneg (sq_nonneg (U x y)) (hw0 (ω y))))).mpr
    simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hw
  refine hi.integrableOn.congr_fun ?_ (hω measurableSet_Ici)
  intro y hy
  simp only [he _ (show 1 ≤ ω y from hy), Real.norm_eq_abs, sq_abs, mul_comm]

theorem integrable_of_pair_moment (hω : Measurable ω) (hφ : Weight φ)
    (hm : (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
      ∂(spectralMeasure U ω u + spectralMeasure U ω v)) < ∞) :
    IntegrableOn (fun y => Real.exp (Θ * φ (ω y)) * ω y ^ q *
      (‖U u y‖ ^ 2 + ‖U v y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  rw [lintegral_add_measure, ENNReal.add_lt_top] at hm
  simpa only [Pi.add_def, mul_add] using
    (integrable_of_moment hω hφ hm.1).add (integrable_of_moment hω hφ hm.2)

theorem supercritical_of_pair_moments {σ : ℝ} (hσ : σ ≤ 1/4)
    (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hm : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * LogWeights.weight σ w) * w ^ q)
        ∂(spectralMeasure U ω u + spectralMeasure U ω v)) < ∞) :
    ∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
      MemLp (fun y => Real.exp (r * ω y ^ (1/s)) • U u y) 2 ν ∧
      MemLp (fun y => Real.exp (r * ω y ^ (1/s)) • U v y) 2 ν := by
  refine LogWeights.supercritical_domains hσ hω (Filter.Eventually.of_forall hn)
    (Lp.memLp _) (Lp.memLp _) ?_
  have hφ : Weight (LogWeights.weight σ) :=
    ⟨LogWeights.weight_mono hσ,fun _ hx => LogWeights.weight_nonneg hx⟩
  simpa only [one_mul, Real.rpow_one] using
    integrable_of_pair_moment hω hφ (hm 1 one_pos 1 one_pos)

end Damping.Sparse
