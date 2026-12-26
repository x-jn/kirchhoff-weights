module

public import Weights.BoundaryRegularModelGevreyCore
public import Weights.BoundaryRegularModelIntrinsic
public import Weights.BoundaryRegularModelPowerLaw

@[expose] public section

/-!
# Common Gevrey data for the abstract operator example

The order and the radius are quantified after the pair of initial vectors.
The result concerns the actual spectral exponential of the original real
operator, with no pure point hypothesis.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set MeasureTheory Damping Real
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {γ : ℝ → ℝ} {δ σ ε T : ℝ} {P Q D : ℝ → E}

/-- All orders above the given threshold, all positive radii and a
single pair of vectors. -/
def AllGevreyRadii (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (s₀ : ℝ) (x y : E) : Prop :=
  ∀ s : ℝ, s₀ < s → ∀ r : ℝ, 0 < r →
    (∃ z, HasFrequencyValue hA hn (fun t => exp (r * t ^ (1/s))) x z) ∧
      ∃ z, HasFrequencyValue hA hn (fun t => exp (r * t ^ (1/s))) y z

theorem IntrinsicOutcome.gevrey
    (h : IntrinsicOutcome hA hn γ (LogWeights.weight σ) ε T P Q D)
    (hσ : σ ≤ 1/4) :
    AllGevreyRadii hA hn (1 / (1 - 2 * σ)) (P 0) (Q 0) := by
  have hm := h.2.2.2.1 1 zero_lt_one 1 zero_lt_one
  simp only [one_mul,Real.rpow_one] at hm
  exact gevrey_pair_of_log_moment hσ hm

theorem IntrinsicOutcome.gevrey_undamped
    (h : IntrinsicOutcome hA hn (fun _ => 0) (LogWeights.weight 0) ε T P Q D) :
    AllGevreyRadii hA hn 1 (P 0) (Q 0) := by
  simpa using h.gevrey (by norm_num)

/-- Abstract Gevrey transfer with the graph tower and acceleration
retained for subsequent spatial realizations. -/
theorem intrinsic_gevrey_outcome (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hσ : σ ≤ 1/4)
    (h : Spectral.OperatorExample hA (Spectral.nonnegative_iff.mpr hn)
      γ (LogWeights.weight σ) ε) :
    ∃ (T : ℝ) (P Q D : ℝ → E),
      IntrinsicOutcome hA hn γ (LogWeights.weight σ) ε T P Q D ∧
      AllGevreyRadii hA hn (1 / (1 - 2 * σ)) (P 0) (Q 0) ∧
      ∃ (X : ℕ → ℝ → E) (Z : ℝ → E), X 0 = P ∧
        (∀ k, ∀ t ∈ Ico 0 T, (X k t,X (k+1) t) ∈ A.graph) ∧
        (∀ k, ContDiffOn ℝ ∞ (X k) (Ico 0 T)) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt (X 0) (Q t) (Ico 0 T) t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
        ∀ t ∈ Ico 0 T, Z t + (2 : ℝ) • D t + (1 + ⟪X 1 t,X 0 t⟫) • X 1 t = 0 := by
  obtain ⟨T,P,Q,D,hi,hg⟩ := intrinsic_outcome hA hn hγ h
  exact ⟨T,P,Q,D,hi,hi.gevrey hσ,hg⟩

/-- The effective exponent has already been set to zero if δ vanishes,
so the threshold becomes one independently of σ in that case. -/
theorem IntrinsicOutcome.power_gevrey
    (h : IntrinsicOutcome hA hn (Powers.power δ σ)
      (LogWeights.weight (effectiveExponent δ σ)) ε T P Q D)
    (hlt : σ < 1/4) :
    AllGevreyRadii hA hn (if δ = 0 then 1 else 1 / (1 - 2 * σ)) (P 0) (Q 0) := by
  have he := h.gevrey (effectiveExponent_lt δ hlt).le
  by_cases hd : δ = 0
  · simpa [hd] using he
  · simpa [effectiveExponent,hd] using he

end Kirchhoff.Weights
