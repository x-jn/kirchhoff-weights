module

public import Damping.DichotomyIntrinsic
public import Damping.GlobalIndependent

@[expose] public section

/-!
# A single global pair of Hilbert curves

The initial vectors and integral conditions are intrinsic. A concrete
model of the given operator is supplied. The same pair of curves works
in every other model, and agrees with every competing solution on its
forward interval.
-/

open Set MeasureTheory

namespace Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {γ φ m : ℝ → ℝ}

/-- Positive direction with the physical solution quantified before the
arbitrary spectral coordinate system. The first conclusion also exhibits
a model, independently of the universe used for the second conclusion. -/
theorem dichotomy_positive_independent (hA : IsSelfAdjoint A) (h : Nonnegative A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m)
    (hdata : ∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : s, UnitInterval) → ℝ),
          Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
            Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        Evolution V ξ (γ ∘ ξ) m (Ici 0) p q P Q ∧
          ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
            ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t := by
  obtain ⟨s, μ, hfin, U, ω, hU, hd, P, Q, hs, _⟩ :=
    dichotomy_positive hA h hγ hφ hI hm hdata
  refine ⟨P, Q, ⟨s, μ, hfin, U, ω, hU, hd, hs⟩, ?_⟩
  intro Y inst ν V ξ hV
  have hgm : Monotone (fun x : Ici (0 : ℝ) => γ x) :=
    fun x y hxy => hγ.1 x.property y.property hxy
  have unique : ∀ J : Set ℝ, J.OrdConnected →
      ∀ R S, Evolution V ξ (γ ∘ ξ) m J p q R S →
        ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t := by
    intro J hJ R S hRS t ht ht0
    exact hs.independent hRS hU hV hA h hgm.measurable hγ.2.1 hm ordConnected_Ici hJ ht0 ht ht0
  obtain ⟨R, S, hRS, _⟩ := hV.solvable_of_intrinsic_integral hA h hγ hφ hI hm hdata
  have he := unique (Ici 0) ordConnected_Ici R S hRS
  exact ⟨hRS.congr_on (fun t ht => (he t ht ht).1) (fun t ht => (he t ht ht).2), unique⟩

end Damping.Spectral
