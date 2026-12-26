module

public import Weights.BoundaryRegularModelIntrinsic

@[expose] public section

/-!
# The high-frequency integral in the operator statement

The spectral projections identify the full initial measure with its
restriction to [1,∞). A monotone weight on this half-line need have no
measurable extension below it.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set MeasureTheory Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {T ε Θ q : ℝ} {P Q D : ℝ → E} {γ φ : ℝ → ℝ}

theorem IntrinsicOutcome.restrict_initial (h : IntrinsicOutcome hA hn γ φ ε T P Q D) :
    (frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0)).restrict (Ici 1) =
      frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0) := by
  rw [Measure.restrict_add,← frequencyMeasure_projected hA hn measurableSet_Ici,
    ← frequencyMeasure_projected hA hn measurableSet_Ici,h.2.1,h.2.2.1]

theorem IntrinsicOutcome.high_moments (h : IntrinsicOutcome hA hn γ φ ε T P Q D)
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ t in Ici 1, ENNReal.ofReal (Real.exp (Θ * φ t) * t ^ q)
      ∂(frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0))) < ⊤ := by
  rw [h.restrict_initial]
  exact h.2.2.2.1 Θ hΘ q hq

theorem IntrinsicOutcome.high_integrable (h : IntrinsicOutcome hA hn γ φ ε T P Q D)
    (hφ : MonotoneOn φ (Ici 1)) (hΘ : 0 < Θ) (hq : 0 < q) :
    IntegrableOn (fun t => Real.exp (Θ * φ t) * t ^ q) (Ici 1)
      (frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0)) := by
  let ν := frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0)
  have hm : AEMeasurable φ (ν.restrict (Ici 1)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ici
    have hm' : Monotone (fun t : Ici (1 : ℝ) => φ t) :=
      fun s t hst => hφ s.property t.property hst
    exact hm'.measurable
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν.restrict (Ici 1)]
      (fun t => Real.exp (Θ * φ t) * t ^ q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans ht) _)
  exact ⟨((aemeasurable_const.mul hm).exp.mul (measurable_id'.pow_const q).aemeasurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (h.high_moments hΘ hq)⟩

end Kirchhoff.Weights
