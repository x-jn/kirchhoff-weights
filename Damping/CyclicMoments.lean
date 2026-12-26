module

public import Damping.CyclicPolynomials
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-!
# Uniqueness of a compact scalar measure from its power moments
-/
noncomputable section

open Set MeasureTheory Polynomial
open scoped unitInterval

namespace Damping.Cyclic

private theorem continuous_test_integral (μ : Measure I) [IsFiniteMeasure μ] :
    Continuous (fun f : C(I, ℝ) => ∫ t, f t ∂μ) := by
  have h (f : C(I, ℝ)) :
      (∫ t, f t ∂μ) = ∫ t, (ContinuousMap.toLp 1 μ ℝ f) t ∂μ :=
    (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)).symm
  simp_rw [h]
  exact continuous_integral.comp (ContinuousMap.toLp 1 μ ℝ).continuous

private theorem polynomial_integral (μ : Measure I) [IsFiniteMeasure μ]
    (p : Polynomial ℝ) :
    (∫ t, (onInterval ℝ p) t ∂μ) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ t : I, (t : ℝ) ^ k ∂μ := by
  change (∫ t : I, p.eval (t : ℝ) ∂μ) = _
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ (f := fun k (t : I) => p.coeff k * (t : ℝ) ^ k)]
  · simp_rw [integral_const_mul]
  · intro k _
    exact (continuous_const.mul (continuous_subtypeVal.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem eq_of_moments {μ ν : Measure I} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t : I, (t : ℝ) ^ n ∂μ) = ∫ t : I, (t : ℝ) ^ n ∂ν) :
    μ = ν := by
  have he (f : C(I, ℝ)) : (∫ t, f t ∂μ) = ∫ t, f t ∂ν := by
    apply (onInterval_dense ℝ).induction
      (P := fun g => (∫ t, g t ∂μ) = ∫ t, g t ∂ν)
    · rintro _ ⟨p,rfl⟩
      rw [polynomial_integral, polynomial_integral]
      exact Finset.sum_congr rfl fun k _ => congrArg (p.coeff k * ·) (h k)
    · exact isClosed_eq (continuous_test_integral μ) (continuous_test_integral ν)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => he f.toContinuousMap

end Damping.Cyclic
