module

public import Damping.DiniMeasure

@[expose] public section

/-!
# The cubic and linear moments in the data condition

The identities are stated for nonnegative integrals. Integrability of their
sum in the multiplication model follows exactly from their finiteness.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E} {ψ : ℝ → ℝ}

theorem spectralMoment_cubic (hω : Measurable ω)
    (hu : AEStronglyMeasurable u ν) (hψ : MonotoneOn ψ (Ici 1)) :
    spectralMoment (spectralMeasure ν ω u) 3 ψ =
      ∫⁻ y in {y | 1 ≤ ω y},
        ENNReal.ofReal (ω y * Real.exp (ψ (ω y)) * ‖ω y • u y‖ ^ 2) ∂ν := by
  rw [spectralMoment_eq hω hu hψ]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  apply congrArg ENNReal.ofReal
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [InnerProductSpace ℝ E] in
theorem spectralMoment_linear (hω : Measurable ω)
    (hv : AEStronglyMeasurable v ν) (hψ : MonotoneOn ψ (Ici 1)) :
    spectralMoment (spectralMeasure ν ω v) 1 ψ =
      ∫⁻ y in {y | 1 ≤ ω y},
        ENNReal.ofReal (ω y * Real.exp (ψ (ω y)) * ‖v y‖ ^ 2) ∂ν := by
  rw [spectralMoment_eq hω hv hψ]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  apply congrArg ENNReal.ofReal
  ring

theorem spectralMoment_pair (hω : Measurable ω)
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hψ : MonotoneOn ψ (Ici 1)) :
    spectralMoment (spectralMeasure ν ω u) 3 ψ +
        spectralMoment (spectralMeasure ν ω v) 1 ψ =
      ∫⁻ y in {y | 1 ≤ ω y}, ENNReal.ofReal
        (ω y * Real.exp (ψ (ω y)) * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)) ∂ν := by
  have hmeas : AEMeasurable (fun y =>
      ENNReal.ofReal (ω y * Real.exp (ψ (ω y)) * ‖ω y • u y‖ ^ 2))
      (ν.restrict {y | 1 ≤ ω y}) :=
    ((weighted_factor_measurable hω hψ).mul
      (((hω.aestronglyMeasurable.smul hu).norm.pow 2).restrict)).aemeasurable.ennreal_ofReal
  rw [spectralMoment_cubic hω hu hψ, spectralMoment_linear hω hv hψ,
    ← lintegral_add_left' hmeas]
  have hs : MeasurableSet {y | 1 ≤ ω y} := hω measurableSet_Ici
  refine setLIntegral_congr_fun hs ?_
  intro y hy
  have hy0 : 0 ≤ ω y := zero_le_one.trans (show 1 ≤ ω y from hy)
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]

/-- Exactly the weight in the positive direction, including any atom at
one. The velocity has a linear frequency factor. -/
theorem hasData_iff_spectralMoments (hω : Measurable ω)
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hψ : MonotoneOn ψ (Ici 1)) :
    HasData ν ω ψ u v ↔
      spectralMoment (spectralMeasure ν ω u) 3 ψ +
        spectralMoment (spectralMeasure ν ω v) 1 ψ < ⊤ := by
  let f := fun y => ω y * Real.exp (ψ (ω y)) * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)
  have hm : AEStronglyMeasurable f (ν.restrict {y | 1 ≤ ω y}) :=
    (weighted_factor_measurable hω hψ).mul
      ((((hω.aestronglyMeasurable.smul hu).norm.pow 2).add (hv.norm.pow 2)).restrict)
  have hs : MeasurableSet {y | 1 ≤ ω y} := hω measurableSet_Ici
  have hp : (0 : Y → ℝ) ≤ᵐ[ν.restrict {y | 1 ≤ ω y}] f := by
    filter_upwards [ae_restrict_mem hs] with y hy
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (show 1 ≤ ω y from hy))
      (Real.exp_pos _).le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [spectralMoment_pair hω hu hv hψ]
  exact ⟨fun h => (hasFiniteIntegral_iff_ofReal hp).mp h.2,
    fun h => ⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr h⟩⟩

/-- The same radius is used in both moments. -/
theorem data_at_radius_iff (hω : Measurable ω) (hd : Local.InDomain ν ω u v)
    (hψ : Weight ψ) :
    (∃ r > (0 : ℝ), HasData ν ω (fun x => r * ψ x) u v) ↔
    ∃ r > (0 : ℝ),
      spectralMoment (spectralMeasure ν ω u) 3 (fun x => r * ψ x) +
        spectralMoment (spectralMeasure ν ω v) 1 (fun x => r * ψ x) < ⊤ := by
  refine exists_congr fun r => and_congr_right fun hr => ?_
  exact hasData_iff_spectralMoments hω hd.measU hd.measV
    (fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hψ.1 hx hy hxy) hr.le)

end Damping.Dini
