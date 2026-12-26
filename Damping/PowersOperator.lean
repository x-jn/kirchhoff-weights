module

public import Damping.PowersOperatorData
public import Damping.PowersCorollaries

@[expose] public section

/-!
# Power-damping applications for any nonnegative self-adjoint operator

The graph data and the Gevrey data are specified through measures of
the original operator. No spectral representation, lower frequency bound
or smallness condition enters the hypotheses of the existence theorems.
-/

noncomputable section

open Set MeasureTheory Real

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
  {A : H →ₗ.[𝕜] H} {ω : Y → ℝ} {p q : H} {m : ℝ → ℝ} {δ σ s : ℝ}

omit [CompleteSpace H] in
theorem Represents.graph_power_global (hU : Represents A U ω)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2)
    (hm : KirchhoffLaw m) (hp : InPower U ω (3/4) p) (hq : InPower U ω (1/4) q) :
    Solvable U ω (Powers.power δ σ ∘ ω) m p q :=
  hU.lift_unique (Powers.graph_global hδ hσ hle hm hU.1 hU.2.1
    (hU.domain_iff.mpr ⟨hp,hq⟩))

/-- Both endpoints belong to the global regime. The right endpoint
uses the square-root minorant with the original linear damping. -/
theorem global_power (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hle : σ ≤ 1/2) (hm : KirchhoffLaw m)
    (hp : (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA hnn p) < ⊤)
    (hq : (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA hnn q) < ⊤) :
    ∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
        Represents A U ω ∧ (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
          Solvable U ω (Powers.power δ σ ∘ ω) m p q := by
  obtain ⟨I,μ,hfin,U,ω,hU⟩ := exists_representation hA hnn
  have hd := hU.domain_iff.mp ((hU.localDomain_iff_intrinsic hA hnn p q).mpr ⟨hp,hq⟩)
  exact ⟨I,μ,hfin,U,ω,hU,hd,hU.graph_power_global hδ hσ hle hm hd.1 hd.2⟩

theorem Represents.gevrey_power_global (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) (hsc : s ≤ Powers.critical σ)
    (hm : KirchhoffLaw m) (hp : GevreyDomain hA hnn s p) (hq : GevreyDomain hA hnn s q) :
    Solvable U ω (Powers.power δ σ ∘ ω) m p q :=
  hU.lift_unique (Powers.gevrey_global hδ hσ hlt hs hsc hm hU.1 hU.2.1
    ((hU.gevrey_iff_intrinsic hA hnn s p).mpr hp)
    ((hU.gevrey_iff_intrinsic hA hnn s q).mpr hq))

/-- An operator statement at every order up to and including the
critical order. The components may have different positive radii. -/
theorem global_power_gevrey (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) (hsc : s ≤ Powers.critical σ)
    (hm : KirchhoffLaw m) (hp : GevreyDomain hA hnn s p) (hq : GevreyDomain hA hnn s q) :
    ∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
        Represents A U ω ∧ (∀ a : ℝ, 0 ≤ a → InPower U ω a p ∧ InPower U ω a q) ∧
          Solvable U ω (Powers.power δ σ ∘ ω) m p q := by
  obtain ⟨I,μ,hfin,U,ω,hU⟩ := exists_representation hA hnn
  exact ⟨I,μ,hfin,U,ω,hU,fun _ ha => ⟨hp.inPower hU hs ha,hq.inPower hU hs ha⟩,
    hU.gevrey_power_global hA hnn hδ hσ hlt hs hsc hm hp hq⟩

theorem global_power_critical (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hm : KirchhoffLaw m)
    (hp : GevreyDomain hA hnn (Powers.critical σ) p)
    (hq : GevreyDomain hA hnn (Powers.critical σ) q) :
    ∃ (I : Set H) (μ : I → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)) (ω : (Σ _ : I, UnitInterval) → ℝ),
        Represents A U ω ∧ (∀ a : ℝ, 0 ≤ a → InPower U ω a p ∧ InPower U ω a q) ∧
          Solvable U ω (Powers.power δ σ ∘ ω) m p q :=
  global_power_gevrey hA hnn hδ hσ hlt
    (zero_lt_one.trans_le (Powers.critical_range hσ hlt).1) le_rfl hm hp hq

end Damping.Spectral
