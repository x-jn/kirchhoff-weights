module

public import Damping.PowersGevrey
public import Damping.LogWeightsSpectral
public import Damping.LogWeights

@[expose] public section

/-!
# Common exponential operator domains

The proof is a statement on the spectral representation, including any
continuous part of the measure and any zero-frequency subspace.
-/

noncomputable section

open MeasureTheory Set Real

namespace Damping.LogWeights

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E} {δ σ : ℝ}

/-- At fixed order and radius the conclusion is membership in the domain
of the multiplier exp(r A^(1/(2s))). The same data work for every choice. -/
theorem supercritical_domains (hσ : σ ≤ 1/4) (hm : Measurable ω)
    (hω : ∀ᵐ y ∂ν, 0 ≤ ω y) (hu : MemLp u₀ 2 ν) (hv : MemLp v₀ 2 ν)
    (hh : IntegrableOn (fun y =>
      exp (weight σ (ω y)) * ω y * (‖u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    ∀ s : ℝ, Powers.critical σ < s → ∀ r : ℝ, 0 < r →
      MemLp (fun y => exp (r * ω y ^ (1/s)) • u₀ y) 2 ν ∧
      MemLp (fun y => exp (r * ω y ^ (1/s)) • v₀ y) 2 ν := by
  intro s hs r hr
  obtain ⟨h₀,h₁⟩ := supercritical_spectral hσ hm hω hu hv hh s hs r hr
  exact ⟨(Powers.memLp_exp_iff hm).mpr ⟨hu.aestronglyMeasurable,h₀⟩,
    (Powers.memLp_exp_iff hm).mpr ⟨hv.aestronglyMeasurable,h₁⟩⟩

/-- The common weight still works if the damping coefficient vanishes. -/
theorem common_finite_including_zero (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    IntegrableOn (fun x => (1 + Powers.power δ σ x) *
      (weight σ x + Powers.power δ σ x) / x ^ 2) (Ioi 1) := by
  rcases hδ.eq_or_lt with h | h
  · subst δ
    simp only [Powers.power, zero_mul, add_zero, one_mul]
    have hm : MonotoneOn (weight σ) (Ici 1) := weight_mono hlt.le
    have hh : AEMeasurable (weight σ) (volume.restrict (Ioi 1)) := by
      apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
      have hmf : Monotone (fun t : Ioi (1 : ℝ) => weight σ t) :=
        fun x y hxy => hm (mem_Ioi.mp x.property).le (mem_Ioi.mp y.property).le hxy
      exact hmf.measurable
    have hn := (measurable_id' (α := ℝ)).aemeasurable
      (μ := volume.restrict (Ioi 1)) |>.pow_const (2 : ℕ)
    refine Integrable.mono' (weight_integrable σ) (hh.div hn).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 := mem_Ioi.mp hx
    have hxp := zero_lt_one.trans hx1
    have hw := weight_nonneg (σ := σ) hx1.le
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hxp, Real.rpow_two,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hw (one_le_rpow hx1.le (by positivity))) (sq_nonneg _)
  · exact weight_dini h hσ hlt

end Damping.LogWeights
