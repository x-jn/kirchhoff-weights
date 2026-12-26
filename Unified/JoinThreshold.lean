module

public import Unified.JoinString
public import Unified.Positive
public import Damping.PowersCorollaries

@[expose] public section

/-! # The sharp integral criterion and the two alternatives -/

noncomputable section
namespace Kirchhoff.Threshold
open Weights Set MeasureTheory Damping Damping.Spectral

variable {γ φ : ℝ → ℝ}

theorem finite_string (hγ : RegularDamping γ) (hφ : IsWeight φ) :
    Damping.String.Counterexample γ φ ↔ integral γ φ < ⊤ :=
  ⟨necessary hγ hφ,fun h =>
    negative_case γ φ hγ (weight_iff.mpr hφ)
      (converges_iff_profile.mpr ((finite_iff hγ hφ).mp h))⟩

theorem all_string_data (hγ : RegularDamping γ) (hφ : IsWeight φ) :
    Powers.EveryWeightedGlobal γ φ ↔ integral γ φ = ⊤ :=
  Powers.every_weighted_global_iff_of_negative hγ (weight_iff.mpr hφ) (negative_case γ φ)

theorem undamped (hφ : IsWeight φ) :
    (Breakdown φ ↔ (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) < ⊤) ∧
    ((∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) → GlobalString f g) ↔
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (φ x / x^2)) = ⊤) :=
  ⟨(breakdown_iff_finite hφ).trans (zero_finite_iff hφ).symm,
    (global_iff_divergent hφ).trans (zero_top_iff hφ).symm⟩

universe u v

/-- In the divergent branch the operator and the law are arbitrary.
The finite branch constructs one smooth wave on the real Dirichlet string. -/
theorem dichotomy (hγ : RegularDamping γ) (hφ : IsWeight φ) :
    (integral γ φ = ⊤ →
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) (h : Nonnegative A) (p q : H) (m : ℝ → ℝ),
      KirchhoffLaw m →
      (∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) →
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
            Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        Evolution V ξ (γ ∘ ξ) m (Ici 0) p q P Q ∧
          ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
            ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t) ∧
    (integral γ φ < ⊤ → ∀ τ ε : ℝ, 0 < τ → 0 < ε →
      ∃ T ∈ Ioo 0 τ, ∃ w, Damping.String.PhysicalSingularity γ φ T (1001/2) w ∧
        4 * (∫ t in Ico 0 T, Damping.String.spatialPower γ w t) < ε) := by
  constructor
  · intro hdiv H hH hI hC A hA h p q m hm hd
    exact positive A hA h p q hγ hφ hm hdiv hd
  · intro hf τ ε hτ hε
    have hi := converges_iff_profile.mpr ((finite_iff hγ hφ).mp hf)
    obtain ⟨Q,S,hS,hT,hL⟩ :=
      short_strong_string hγ (weight_iff.mpr hφ) hi hτ hε
    have hp := hS.physical
    rw [show ((1001/2000:ℝ)/2)/(1/2000) = 1001/2 by norm_num] at hp
    exact ⟨S.time,⟨hp.time_pos,hT⟩,S.field,hp,hL⟩

end Kirchhoff.Threshold
