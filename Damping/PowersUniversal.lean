module

public import Damping.PowersOperator
public import Damping.GlobalCompare

@[expose] public section

/-!
# Power damping in every spectral representation

The two curves in the original Hilbert space are chosen before the
spectral model. The operator may have a kernel and there is no lower
bound on the positive frequencies.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.Spectral

universe v

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {A : H →ₗ.[𝕜] H} {p q : H} {m : ℝ → ℝ} {δ σ s : ℝ}

/-- Both endpoints are included. At one half the equation in every
representation still uses the original linear damping in the frequency. -/
theorem global_power_independent (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2) (hm : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ P Q : ℝ → H,
      (∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        (InPower V ξ (3/4) p ∧ InPower V ξ (1/4) q) ∧
        UniqueEvolution V ξ (Powers.power δ σ ∘ ξ) m p q P Q := by
  obtain ⟨I,μ,hfin,U,ω,hU,_,P,Q,hPQ,hu⟩ :=
    global_power hA hnn hδ hσ hle hm hp hq
  refine ⟨P,Q,⟨I,μ,hfin,U,ω,hU,hPQ,hu⟩,?_⟩
  intro Y inst ν V ξ hV
  have hd := hV.domain_iff.mp ((hV.localDomain_iff_intrinsic hA hnn p q).mpr ⟨hp,hq⟩)
  obtain ⟨R,S,hRS,_⟩ := hV.graph_power_global hδ hσ hle hm hd.1 hd.2
  have hn : 0 ≤ σ := by linarith
  exact ⟨hd,(hPQ.compare_global hRS hU hV hA hnn
    ((Powers.power_measurable δ hn).comp measurable_subtypeVal)
    (fun _ hx => Powers.power_nonneg hδ.le σ hx) hm).1⟩

/-- All the orders through the critical order use the same intrinsic
Gevrey test, with a separate radius allowed for each component. -/
theorem global_power_gevrey_independent (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) (hsc : s ≤ Powers.critical σ)
    (hm : KirchhoffLaw m) (hp : GevreyDomain hA hnn s p) (hq : GevreyDomain hA hnn s q) :
    ∃ P Q : ℝ → H,
      (∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
          Represents A U ω ∧ UniqueEvolution U ω (Powers.power δ σ ∘ ω) m p q P Q) ∧
      ∀ (Y : Type v) [MeasurableSpace Y] (ν : Measure Y)
        (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ξ : Y → ℝ), Represents A V ξ →
        (∀ a : ℝ, 0 ≤ a → InPower V ξ a p ∧ InPower V ξ a q) ∧
        UniqueEvolution V ξ (Powers.power δ σ ∘ ξ) m p q P Q := by
  obtain ⟨I,μ,hfin,U,ω,hU,_,P,Q,hPQ,hu⟩ :=
    global_power_gevrey hA hnn hδ hσ hlt hs hsc hm hp hq
  refine ⟨P,Q,⟨I,μ,hfin,U,ω,hU,hPQ,hu⟩,?_⟩
  intro Y inst ν V ξ hV
  obtain ⟨R,S,hRS,_⟩ := hV.gevrey_power_global hA hnn hδ hσ hlt hs hsc hm hp hq
  exact ⟨fun _ ha => ⟨hp.inPower hV hs ha,hq.inPower hV hs ha⟩,
    (hPQ.compare_global hRS hU hV hA hnn
      ((Powers.power_measurable δ hσ).comp measurable_subtypeVal)
      (fun _ hx => Powers.power_nonneg hδ.le σ hx) hm).1⟩

end Damping.Spectral
