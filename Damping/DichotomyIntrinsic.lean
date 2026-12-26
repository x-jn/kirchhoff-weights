module

public import Damping.DichotomyIntrinsicData
public import Damping.DichotomyGlobal
public import Damping.DiniProfiles

@[expose] public section

/-!
# The divergent branch for an arbitrary nonnegative self-adjoint operator

The frequency measures in the hypothesis are constructed from the
operator. The multiplication representation, graph-domain membership,
and the existence and uniqueness assertions are conclusions.
-/

open Set MeasureTheory

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {γ φ m : ℝ → ℝ}

/-- The conclusion is valid in every multiplication representation of
the operator, with exactly the same integral condition on the data. -/
theorem Represents.solvable_of_intrinsic_integral
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}
    (hU : Represents A U ω) (hA : IsSelfAdjoint A) (h : Nonnegative A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    Solvable U ω (γ ∘ ω) m p q := by
  obtain ⟨hd, hD⟩ := (hU.intrinsic_integrals_iff_data hA h hφ).mp hdata
  exact hU.lift_unique (global_of_divergent_integral hγ hφ hI hm hU.1 hU.2.1
    (hU.domain_iff.mpr hd) hD)

/-- The positive direction, including the existence of an onto spectral
representation for the given operator. No hypothesis on the multiplicity,
the kernel or the bottom of the positive spectrum is made. -/
theorem dichotomy_positive (hA : IsSelfAdjoint A) (h : Nonnegative A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
        Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
          Solvable U ω (γ ∘ ω) m p q := by
  obtain ⟨s, μ, hfin, U, ω, hU⟩ := exists_representation hA h
  exact ⟨s, μ, hfin, U, ω, hU, ((hU.intrinsic_integrals_iff_data hA h hφ).mp hdata).1,
    hU.solvable_of_intrinsic_integral hA h hγ hφ hI hm hdata⟩

end Damping.Spectral
