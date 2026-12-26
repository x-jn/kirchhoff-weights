module

public import Unified.Criterion
public import Damping.DichotomyIndependent
public import Damping.PowersNecessity

@[expose] public section

/-! # Divergence in the unified criterion and necessity for the string -/

noncomputable section
open Set MeasureTheory Damping
namespace Kirchhoff.Threshold

universe v
variable {γ φ m : ℝ → ℝ}

/-- An actual blow-up forces finiteness, without invoking the construction. -/
theorem necessary (hγ : RegularDamping γ) (hφ : Weights.IsWeight φ)
    (h : Damping.String.Counterexample γ φ) :
    integral γ φ < ⊤ := by
  obtain ⟨u,v,T,x,y,hw,hs,-,hb⟩ := h
  exact (Waits.finite_iff hγ.1 hγ.2.1 hφ.2 hφ.1).mp
    (hs.converges_of_positive hb hγ (weight_iff.mpr hφ) hw Damping.dichotomy_positive)

open Damping.Spectral

/-- Only the operator and the two vectors are required as operator data.
The two frequency measures are intrinsic and the powers are distinct. -/
theorem positive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) (h : Nonnegative A) (p q : H)
    (hγ : RegularDamping γ) (hφ : Weights.IsWeight φ) (hm : KirchhoffLaw m)
    (hdiv : integral γ φ = ⊤)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
            Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        Evolution V ξ (γ ∘ ξ) m (Ici 0) p q P Q ∧
          ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
            ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t :=
  Damping.Spectral.dichotomy_positive_independent hA h hγ (weight_iff.mpr hφ) hdiv hm hdata

end Kirchhoff.Threshold
