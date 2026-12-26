module

import Solution

/-!
# Acceptance tests for the Stieltjes theorem and power damping

The operator and data precede the choice of spectral coordinates.
The second test uses only the real operator spectrum for the gap and
checks both the pointwise estimate and all positive-time powers.
-/

open Set MeasureTheory

namespace Damping.Spectral.Checks

universe v

section General

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m γ ρ φ : ℝ → ℝ}

theorem global_physical (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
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
    ∃ P Q : ℝ → H, P 0 = p ∧ Q 0 = q ∧ ContinuousOn P (Ici 0) ∧ ContinuousOn Q (Ici 0) ∧
      (letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
       ∀ t ≥ 0, HasDerivWithinAt P (Q t) (Ici 0) t) ∧
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        (∃ X W : ℝ → H, ContinuousOn X (Ici 0) ∧ ContinuousOn W (Ici 0) ∧
          ∀ t ≥ 0, Multiplies V (fun y => ξ y ^ (2 * (3/4 : ℝ))) (P t) (X t) ∧
            Multiplies V (fun y => ξ y ^ (2 * (1/4 : ℝ))) (Q t) (W t)) ∧
        (∃ u v, Local.IsSolution ν ξ (γ ∘ ξ) m (Ici 0) 0 (V p) (V q) u v ∧
          ∀ t ≥ 0, ⇑(V (P t)) =ᵐ[ν] u t ∧ ⇑(V (Q t)) =ᵐ[ν] v t) ∧
        (∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
          ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t) ∧
        (unboundedSpectrum A ⊆ (fun r : ℝ => (r : 𝕜)) '' Ici 1 →
          (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ ρ x) → ModalEstimate V ξ (γ ∘ ξ) m p q P Q) := by
  obtain ⟨P,Q,⟨s,μ,hμ,U,ω,hU,hP⟩,hall⟩ :=
    stieltjes_global hA hnn hγ hg hG hρ hcρ hdom hφ hcφ hdiv hLaw hdata
  refine ⟨P,Q,hP.1.initial.1,hP.1.initial.2,hP.1.cont.1,hP.1.cont.2,
    hP.1.derivative,⟨s,μ,hμ,U,ω,hU,hP.1⟩,?_⟩
  intro Y inst ν V ξ hV
  obtain ⟨hsol,hdec⟩ := hall Y ν V ξ hV
  exact ⟨hsol.1.graphs,hsol.1.modal,hsol.2,hdec⟩

/-- Competitors need not use the same realization or the same interval. -/
theorem compatible {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {μ : Measure Z} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}
    {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ} {ξ : Z → ℝ} {P Q R S : ℝ → H}
    {J K : Set ℝ} (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : KirchhoffLaw m) (hJ : J.OrdConnected) (hK : K.OrdConnected)
    (hs : Evolution U ω (γ ∘ ω) m J p q P Q) (hs' : Evolution V ξ (γ ∘ ξ) m K p q R S) :
    ∀ t ∈ J ∩ K, 0 ≤ t → P t = R t ∧ Q t = S t :=
  fun _ ht => hs.independent hs' hU hV hA hnn hγ hg hm hJ hK ht.1 ht.2

end General

section Power

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν}
    {A : H →ₗ.[ℝ] H} {ω : Y → ℝ} {p q : H} {δ σ : ℝ} {m : ℝ → ℝ}

/-- This assertion uses no pointwise gap hypothesis on the chosen frequency. -/
theorem power_physical (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hgap : Kirchhoff.Weights.operatorSpectrum A ⊆ Ici 1)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m) (hp : InPower U ω (3/4) p) (hq : InPower U ω (1/4) q) :
    ∃ (P Q : ℝ → H) (u v : ℝ → Y → ℝ),
      UniqueEvolution U ω (fun y => δ * ω y ^ (2*σ)) m p q P Q ∧
      Local.IsSolution ν ω (fun y => δ * ω y ^ (2*σ)) m (Ici 0) 0 (U p) (U q) u v ∧
      (∀ t ≥ 0, ⇑(U (P t)) =ᵐ[ν] u t ∧ ⇑(U (Q t)) =ᵐ[ν] v t) ∧
      (∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ y ∂ν, ∀ t ≥ (0 : ℝ),
        ‖ω y • u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
          C * Real.exp (-κ * (δ * ω y ^ (2*σ)) * t) *
            (‖ω y • U p y‖ ^ 2 + ‖U q y‖ ^ 2)) ∧
      ∀ t > (0 : ℝ), ∀ a : ℝ, ∃ X W,
        Multiplies U (fun y => ω y ^ (2*a)) (P t) X ∧
        Multiplies U (fun y => ω y ^ (2*a)) (Q t) W := by
  have hg : unboundedSpectrum A ⊆ (fun r : ℝ => (r : ℝ)) '' Ici 1 := by
    rw [unboundedSpectrum_real]
    exact fun r hr => ⟨r,hgap hr,rfl⟩
  obtain ⟨hp',hq'⟩ := (hU.localDomain_iff_intrinsic hA hnn p q).mp
    (hU.domain_iff.mpr ⟨hp,hq⟩)
  obtain ⟨P,Q,_,hall⟩ := power_decay hA hnn hg hδ hσ hlt hLaw hp' hq'
  obtain ⟨hsol,⟨u,v,huv,hcoord,hd⟩,hreg⟩ := hall Y ν U ω hU
  refine ⟨P,Q,u,v,hsol,huv,hcoord,hd,?_⟩
  intro t ht a
  obtain ⟨⟨X,hX⟩,⟨W,hW⟩⟩ := hreg t ht a
  exact ⟨X,W,hX,hW⟩

end Power

#print axioms global_physical
#print axioms compatible
#print axioms power_physical
#print axioms Damping.Spectral.stieltjes_global
#print axioms Damping.Spectral.power_decay
#print axioms Damping.Spectral.resolventBelowOne_iff_spectrum
#print axioms Damping.Spectral.Evolution.independent
#print axioms Damping.global_decay_smoothing

end Damping.Spectral.Checks
