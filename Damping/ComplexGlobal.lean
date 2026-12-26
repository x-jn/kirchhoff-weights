module

public import Unified.Criterion
public import Damping.DichotomyIndependent

@[expose] public section

/-!
# The divergent case over both scalar fields

The spectral representation and the two scalar measures use the original
operator. The curves take values in its Hilbert space and time is real.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Set MeasureTheory Damping Damping.Spectral

universe v
variable {γ φ m : ℝ → ℝ}

/-- Global existence and uniqueness in every spectral model. The choice
of spectral coordinates follows the choice of the two solution curves. -/
theorem positive_scalar {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (A : H →ₗ.[𝕜] H) (hA : IsSelfAdjoint A) (h : Nonnegative A) (p q : H)
    (hγ : RegularDamping γ) (hφ : Weights.IsWeight φ) (hm : KirchhoffLaw m)
    (hdiv : integral γ φ = ⊤)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (Damping.DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
            Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        Evolution V ξ (γ ∘ ξ) m (Ici 0) p q P Q ∧
          ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
            ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t :=
  Damping.Spectral.dichotomy_positive_independent hA h hγ (weight_iff.mpr hφ) hdiv hm hdata

end Kirchhoff.Threshold
