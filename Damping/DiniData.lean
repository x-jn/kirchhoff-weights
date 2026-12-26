module

public import Damping.LocalDefs
public import Damping.ModalBasic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

/-!
# Spectral data for the frequency split

The data class in the dichotomy is unchanged when the first component
is written in terms of `ω • u`. On the high-frequency set it also
controls the initial modal energy for every fixed nonnegative coefficient.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}
    {ψ : ℝ → ℝ} {c : ℝ}

/-- Exact conversion of the two forms of the spectral data bound. -/
theorem data_norm_iff :
    IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) *
      ((ω y) ^ 2 * ‖u y‖ ^ 2 + ‖v y‖ ^ 2)) {y | 1 ≤ ω y} ν ↔
    IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) *
      (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem measurable_pair (hω : Measurable ω) (hd : Local.InDomain ν ω u v) :
    AEMeasurable (fun y => ‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2) ν :=
  (((hω.aestronglyMeasurable.smul hd.measU).norm.pow 2).add
    (hd.measV.norm.pow 2)).aemeasurable

/-- The weight is only assumed monotone on the high-frequency set.
Its values at discontinuities are preserved at spectral atoms. -/
theorem weighted_factor_measurable (hω : Measurable ω) (hm : MonotoneOn ψ (Ici 1)) :
    AEStronglyMeasurable (fun y => ω y * Real.exp (ψ (ω y))) (ν.restrict {y | 1 ≤ ω y}) := by
  have hmeas : Monotone (fun x : ℝ => ψ (max 1 x)) :=
    fun _ _ hxy => hm (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max le_rfl hxy)
  have hs : MeasurableSet {y | 1 ≤ ω y} := hω measurableSet_Ici
  have hcomp : AEMeasurable (fun y => ψ (ω y)) (ν.restrict {y | 1 ≤ ω y}) :=
    (hmeas.measurable.comp hω).aemeasurable.congr
      (ae_restrict_of_forall_mem hs fun y hy => congrArg ψ (max_eq_right hy))
  exact (hω.aemeasurable.mul (Real.continuous_exp.measurable.comp_aemeasurable hcomp))
    |>.aestronglyMeasurable

/-- Convert the spectral data assumption into the weighted energy integral
used in the high-frequency tail estimate. -/
theorem weighted_energy (hω : Measurable ω) (hd : Local.InDomain ν ω u v)
    (hm : MonotoneOn ψ (Ici 1)) (hc : 0 ≤ c)
    (hdata : IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) *
      (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) * Modal.energy c (ω y • u y) (v y))
      {y | 1 ≤ ω y} ν := by
  have he : AEStronglyMeasurable (fun y => Modal.energy c (ω y • u y) (v y)) ν :=
    (hd.measV.norm.pow 2).add (aestronglyMeasurable_const.mul
      ((hω.aestronglyMeasurable.smul hd.measU).norm.pow 2))
  have hs : MeasurableSet {y | 1 ≤ ω y} := hω measurableSet_Ici
  refine Integrable.mono_nonneg (Integrable.const_mul hdata (1 + c))
    ((weighted_factor_measurable hω hm).mul he.restrict) ?_ ?_
  · filter_upwards [ae_restrict_mem hs] with y hy
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (show 1 ≤ ω y from hy))
      (Real.exp_pos _).le) (Modal.energy_nonneg hc _ _)
  · filter_upwards [ae_restrict_mem hs] with y hy
    have hy0 : 0 ≤ ω y := zero_le_one.trans (show 1 ≤ ω y from hy)
    rw [mul_left_comm (1 + c)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hy0 (Real.exp_pos _).le)
    unfold Modal.energy
    linarith only [sq_nonneg ‖ω y • u y‖, mul_nonneg hc (sq_nonneg ‖v y‖)]

/-- Graph-domain data alone suffice at the zero weight. The argument
does not assume a gap in the spectral measure. -/
theorem zero_weight (hω : Measurable ω) (hd : Local.InDomain ν ω u v) :
    IntegrableOn (fun y => ω y * Real.exp 0 *
      (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  simp only [Real.exp_zero, mul_one]
  have hs : MeasurableSet {y | 1 ≤ ω y} := hω measurableSet_Ici
  refine Integrable.mono_nonneg hd.weighted.integrableOn
    ((hω.aemeasurable.mul (measurable_pair hω hd)).restrict.aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_mem hs] with y hy
    exact mul_nonneg (zero_le_one.trans (show 1 ≤ ω y from hy))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact Filter.Eventually.of_forall fun _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem weighted_energy_zero (hω : Measurable ω) (hd : Local.InDomain ν ω u v) (hc : 0 ≤ c) :
    IntegrableOn (fun y => ω y * Real.exp 0 * Modal.energy c (ω y • u y) (v y))
      {y | 1 ≤ ω y} ν :=
  weighted_energy (ψ := fun _ => 0) hω hd (fun _ _ _ _ _ => le_rfl) hc (zero_weight hω hd)

end Damping.Dini
