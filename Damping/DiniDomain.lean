module

public import Damping.DiniData
public import Damping.Statement
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Recovering the graph domain from the data moments

Square-integrable displacement and velocity suffice at low frequencies,
including zero. Above the cutoff the exponential weight is at least one.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E} {ψ : ℝ → ℝ}

private theorem low_control {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (a b : E) :
    Local.density x a b ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hnorm : ‖x • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_left (norm_nonneg _) hx1
  exact mul_le_mul (by linarith only [hx1] : 1 + x ≤ 2)
    (add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm) _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two

private theorem high_control {x w : ℝ} (hx : 1 ≤ x) (hw : 0 ≤ w) (a b : E) :
    Local.density x a b ≤ 2 * (x * Real.exp w * (‖x • a‖ ^ 2 + ‖b‖ ^ 2)) := by
  have hle := le_mul_of_one_le_right (zero_le_one.trans hx) (Real.one_le_exp_iff.mpr hw)
  unfold Local.density
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx, hle])
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The extra graph-domain hypothesis is automatic for data already in
the underlying Hilbert space that satisfy the two weighted moments. -/
theorem domain_of_data (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) (hψ : ∀ x ≥ 1, 0 ≤ ψ x)
    (hdata : HasData ν ω ψ u v) :
    Local.InDomain ν ω u v := by
  have hU := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hV := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  let S := {y | 1 ≤ ω y}
  let F := fun y => ω y * Real.exp (ψ (ω y)) * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)
  have hs : MeasurableSet S := hω measurableSet_Ici
  have hh : Integrable (S.indicator F) ν := (integrable_indicator_iff hs).mpr hdata
  have hm : AEStronglyMeasurable (fun y => Local.density (ω y) (u y) (v y)) ν :=
    (aestronglyMeasurable_const.add hω.aestronglyMeasurable).mul
      (((hω.aestronglyMeasurable.smul hu.aestronglyMeasurable).norm.pow 2).add
        (hv.aestronglyMeasurable.norm.pow 2))
  refine ⟨hu.aestronglyMeasurable, hv.aestronglyMeasurable, hU,
    (((hU.add hV).add hh).const_mul 2).mono_nonneg hm ?_ ?_⟩
  · exact Filter.Eventually.of_forall fun y =>
      mul_nonneg (add_nonneg zero_le_one (hω0 y)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · refine Filter.Eventually.of_forall fun y => ?_
    change Local.density (ω y) (u y) (v y) ≤
      2 * ((‖u y‖ ^ 2 + ‖v y‖ ^ 2) + S.indicator F y)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact (high_control hy (hψ _ hy) (u y) (v y)).trans
        (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) zero_le_two)
    · rw [indicator_of_notMem hy, add_zero]
      exact low_control (hω0 y) (le_of_not_ge hy) (u y) (v y)

end Damping.Dini
