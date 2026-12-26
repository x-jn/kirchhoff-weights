module

import Solution

/-! # The positive and Stieltjes theorems over the complex numbers -/

open Set MeasureTheory Damping Damping.Spectral Kirchhoff Kirchhoff.Threshold

universe v
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ φ ρ m : ℝ → ℝ}

example
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (h : Nonnegative A) (p q : H)
    (hγ : RegularDamping γ) (hφ : Weights.IsWeight φ) (hm : KirchhoffLaw m)
    (hdiv : integral γ φ = ⊤)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    ∃ P Q : ℝ → H, P 0 = p ∧ Q 0 = q ∧
      (letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
       ∀ t ≥ 0, HasDerivWithinAt P (Q t) (Ici 0) t) ∧
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Damping.DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
            Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (γ ∘ ξ) m p q P Q := by
  obtain ⟨P,Q,⟨s,μ,hμ,U,ω,hU,hD,hs⟩,hall⟩ :=
    positive_scalar A hA h p q hγ hφ hm hdiv hdata
  exact ⟨P,Q,hs.initial.1,hs.initial.2,hs.derivative,⟨s,μ,hμ,U,ω,hU,hD,hs⟩,hall⟩

example (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (p q : H)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hρ : Weight ρ) (hcρ : ContinuousOn ρ (Ici 1)) (hdom : ∀ x ≥ 1, ρ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / Osgood.running ρ x)
      ∂(Osgood.highWeight (W := fun x => φ x + ρ x)
        (hφ.1.add hρ.1) (hcφ.add hcρ)).measure) = ⊤)
    (hLaw : KirchhoffLaw m)
    (hdata : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x ^ 3)
        ∂intrinsicMeasure hA hnn p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (φ x) * x)
        ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ P Q : ℝ → H, ContinuousOn P (Ici 0) ∧ ContinuousOn Q (Ici 0) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        UniqueEvolution V ξ (γ ∘ ξ) m p q P Q ∧
        ∀ t ≥ 0, InPower V ξ (3/4) (P t) ∧ InPower V ξ (1/4) (Q t) := by
  obtain ⟨P,Q,⟨_,_,_,_,_,_,hs⟩,hall⟩ :=
    stieltjes_global hA hnn hγ hg hG hρ hcρ hdom hφ hcφ hdiv hLaw hdata
  refine ⟨P,Q,hs.1.cont.1,hs.1.cont.2,?_⟩
  intro Y inst ν V ξ hV
  have hv := (hall Y ν V ξ hV).1
  exact ⟨hv,fun _ ht => hv.1.domain ht⟩

#print axioms Kirchhoff.Threshold.positive_scalar
#print axioms Damping.Spectral.stieltjes_global
