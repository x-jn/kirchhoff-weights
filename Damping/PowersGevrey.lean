module

public import Damping.PowersData
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# Gevrey domains on the full spectral space

The frequency is that of the nonnegative square root of the operator.
Multiplication by the scalar exponential at a fixed radius gives the
same domain as the squared integral in the paper.
-/

noncomputable section

open Set MeasureTheory Real

namespace Damping.Powers

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {f : Y → E} {r s : ℝ}

def Gevrey (ν : Measure Y) (ω : Y → ℝ) (s : ℝ) (f : Y → E) : Prop :=
  ∃ r > (0 : ℝ), MemLp (fun y => exp (r * ω y ^ (1/s)) • f y) 2 ν

theorem memLp_exp_iff (hm : Measurable ω) :
    MemLp (fun y => exp (r * ω y ^ (1/s)) • f y) 2 ν ↔
      AEStronglyMeasurable f ν ∧
      Integrable (fun y => exp (2*r*ω y^(1/s))*‖f y‖^2) ν := by
  let w := fun y => exp (r * ω y ^ (1/s))
  have hw : Measurable w :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hm.pow_const (1/s)))
  have he : (fun y => ‖w y • f y‖ ^ 2) =
      fun y => exp (2*r*ω y^(1/s))*‖f y‖^2 := by
    funext y
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_pow, sq (exp _),
      ← Real.exp_add, ← two_mul, mul_assoc]
  constructor
  · intro hf
    constructor
    · have hi : AEStronglyMeasurable (fun y => (w y)⁻¹ • w y • f y) ν :=
        hw.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable
      exact hi.congr (Filter.Eventually.of_forall fun y =>
        inv_smul_smul₀ (Real.exp_pos (r * ω y ^ (1/s))).ne' (f y))
    · rw [← he]
      exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  · rintro ⟨hf,hi⟩
    rw [← he] at hi
    exact (memLp_two_iff_integrable_sq_norm (hw.aestronglyMeasurable.smul hf)).mpr hi

theorem gevrey_iff (hm : Measurable ω) :
    Gevrey ν ω s f ↔ AEStronglyMeasurable f ν ∧
      ∃ r > (0 : ℝ), Integrable (fun y => exp (2*r*ω y^(1/s))*‖f y‖^2) ν := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨hmf,hi⟩ := (memLp_exp_iff hm).mp h
    exact ⟨hmf,r,hr,hi⟩
  · rintro ⟨hmf,r,hr,hi⟩
    exact ⟨r,hr,(memLp_exp_iff hm).mpr ⟨hmf,hi⟩⟩

end Damping.Powers
