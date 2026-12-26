module

import Solution

open Set MeasureTheory Damping Damping.Spectral
universe v
variable {γ φ m : ℝ → ℝ}

theorem positive_for_every_real_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (hA : IsSelfAdjoint A) (h : Nonnegative A) (p q : H)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hm : KirchhoffLaw m)
    (hdiv : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal ((1+γ x)*(φ x+γ x)/x^2)) = ⊤)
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
  Kirchhoff.Threshold.positive A hA h p q hγ (Kirchhoff.Threshold.weight_iff.mp hφ)
    hm hdiv hdata

example (hg : RegularDamping γ) (hw : Weight φ) (h : Damping.String.Counterexample γ φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal ((1+γ x)*(φ x+γ x)/x^2)) < ⊤ :=
  Kirchhoff.Threshold.necessary hg (Kirchhoff.Threshold.weight_iff.mp hw) h

#print axioms Damping.Spectral.dichotomy_positive_independent
#print axioms Damping.Spectral.dichotomy_positive
#print axioms Damping.global_of_divergent_integral
#print axioms Kirchhoff.Threshold.positive
#print axioms Kirchhoff.Threshold.necessary
#print axioms positive_for_every_real_operator
