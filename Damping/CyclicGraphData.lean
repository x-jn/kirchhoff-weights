module

public import Damping.CyclicMeasure
public import Damping.DiniMeasureData
public import Damping.GlobalGraphSpace

@[expose] public section

/-!
# Reading multiplier domains from a single finite measure

All statements use frequencies of the square root of the operator.
No cutoffs or spectral gaps are imposed on the multiplier domain.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}

theorem scalarMeasure_eq_dini (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) (x : H) :
    scalarMeasure U ω x = Dini.spectralMeasure ν ω (U x) := rfl

/-- This characterization also handles unbounded Borel symbols. -/
theorem inDom_iff_scalarMeasure (hω : Measurable ω) {f : ℝ → ℝ} (hf : Measurable f)
    (x : H) :
    InDom U (fun y => f (ω y)) x ↔
      (∫⁻ r, ENNReal.ofReal (f r ^ 2) ∂scalarMeasure U ω x) < ⊤ := by
  have hm : AEStronglyMeasurable (fun y => f (ω y) • U x y) ν :=
    (hf.comp hω).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  rw [inDom_iff_memLp, memLp_two_iff_integrable_sq_norm hm,
    scalarMeasure_lintegral U ω x hω (F := fun r => ENNReal.ofReal (f r ^ 2))
      (hf.pow_const 2).ennreal_ofReal]
  have he : (∫⁻ y, ENNReal.ofReal (‖U x y‖ ^ 2) * ENNReal.ofReal (f (ω y) ^ 2) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (‖f (ω y) • U x y‖ ^ 2) ∂ν := by
    apply lintegral_congr
    intro y
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm (f _ ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _)]
  rw [he]
  have hp : (0 : Y → ℝ) ≤ᵐ[ν] (fun y => ‖f (ω y) • U x y‖ ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  exact ⟨fun hi => (hasFiniteIntegral_iff_ofReal hp).mp hi.2,
    fun hi => ⟨hm.norm.pow 2, (hasFiniteIntegral_iff_ofReal hp).mpr hi⟩⟩

theorem inPower_iff_scalarMeasure (hω : Measurable ω) (q : ℝ) (x : H) :
    InPower U ω q x ↔
      (∫⁻ r, ENNReal.ofReal ((r ^ (2 * q)) ^ 2) ∂scalarMeasure U ω x) < ⊤ :=
  inDom_iff_scalarMeasure hω (f := fun r => r ^ (2 * q)) (measurable_id.pow_const _) x

theorem hasData_iff_scalarMeasure (hω : Measurable ω)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Ici 1)) (x z : H) :
    HasData ν ω ψ (U x) (U z) ↔
      Dini.spectralMoment (scalarMeasure U ω x) 3 ψ +
        Dini.spectralMoment (scalarMeasure U ω z) 1 ψ < ⊤ :=
  Dini.hasData_iff_spectralMoments hω
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hψ

end Damping.Spectral
