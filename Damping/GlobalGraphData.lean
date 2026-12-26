module

public import Damping.LocalDefs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The two spectral graph exponents

For square-root frequency r the graph multipliers for the displacement
and velocity are r^(3/2) and r^(1/2). The intermediate term r²‖u‖²
is bounded by the displacement graph norm even at low frequencies.
-/

noncomputable section
open Set MeasureTheory Filter
namespace Damping.Local

namespace Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spectral multiplication by a power of the original operator. -/
def factor (q r : ℝ) (x : E) : E := (r ^ (2 * q)) • x

def size (r : ℝ) (x v : E) : ℝ := ‖x‖ ^ 2 + density r x v

theorem factor_three {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖factor (3/4) r x‖ ^ 2 = r ^ 3 * ‖x‖ ^ 2 := by
  unfold factor
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr _), mul_pow,
    ← Real.rpow_mul_natCast hr, show (2 : ℝ) * (3/4) * (↑(2 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast]

theorem factor_one {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖factor (1/4) r x‖ ^ 2 = r * ‖x‖ ^ 2 := by
  unfold factor
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr _), mul_pow,
    ← Real.rpow_mul_natCast hr, show (2 : ℝ) * (1/4) * (↑(2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

theorem size_eq {r : ℝ} (hr : 0 ≤ r) (x v : E) :
    size r x v = ‖x‖ ^ 2 + ‖v‖ ^ 2 + ‖factor (3/4) r x‖ ^ 2 +
      ‖factor (1/4) r v‖ ^ 2 + ‖r • x‖ ^ 2 := by
  rw [factor_three hr, factor_one hr]
  simp only [size, density, norm_smul, Real.norm_of_nonneg hr]
  ring

theorem size_le {r : ℝ} (hr : 0 ≤ r) (x v : E) :
    size r x v ≤ 2 * (‖x‖ ^ 2 + ‖v‖ ^ 2 + ‖factor (3/4) r x‖ ^ 2 +
      ‖factor (1/4) r v‖ ^ 2) := by
  have hw : r ^ 2 ≤ 1 + r ^ 3 := by
    linarith only [hr, mul_nonneg (add_nonneg zero_le_one hr) (sq_nonneg (r - 1))]
  rw [size_eq hr, factor_three hr, norm_smul, Real.norm_of_nonneg hr, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖x‖), sq_nonneg ‖v‖,
    sq_nonneg ‖factor (1/4) r v‖]

theorem below {r : ℝ} (hr : 0 ≤ r) (x v : E) :
    ‖x‖ ^ 2 ≤ size r x v ∧ ‖v‖ ^ 2 ≤ size r x v ∧
    ‖factor (3/4) r x‖ ^ 2 ≤ size r x v ∧ ‖factor (1/4) r v‖ ^ 2 ≤ size r x v := by
  rw [size_eq hr]
  have hx := sq_nonneg ‖x‖
  have hv := sq_nonneg ‖v‖
  have hup := sq_nonneg ‖factor (3/4) r x‖
  have hvp := sq_nonneg ‖factor (1/4) r v‖
  have hrx := sq_nonneg ‖r • x‖
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
    {u v : Y → E}

theorem factor_meas (hmω : Measurable ω) (hu : AEStronglyMeasurable u ν) (q : ℝ) :
    AEStronglyMeasurable (fun y => factor q (ω y) (u y)) ν :=
  (hmω.pow_const (2 * q)).aestronglyMeasurable.smul hu

theorem density_meas (hmω : Measurable ω) (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun y => density (ω y) (u y) (v y)) ν :=
  (aestronglyMeasurable_const.add hmω.aestronglyMeasurable).mul
    (((hmω.aestronglyMeasurable.smul hu).norm.pow 2).add (hv.norm.pow 2))

end Graph

open Graph

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}

/-- The domain in spectral coordinates is exactly the graph domain for
the two fractional powers. -/
theorem inDomain_iff_powers (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    InDomain ν ω u v ↔ MemLp u 2 ν ∧ MemLp v 2 ν ∧
      MemLp (fun y => factor (3/4) (ω y) (u y)) 2 ν ∧
      MemLp (fun y => factor (1/4) (ω y) (v y)) 2 ν := by
  constructor
  · intro h
    have hsize : Integrable (fun y => size (ω y) (u y) (v y)) ν := h.disp.add h.weighted
    have bound {f : Y → E} (hf : AEStronglyMeasurable f ν)
        (hle : ∀ y, ‖f y‖ ^ 2 ≤ size (ω y) (u y) (v y)) :
        MemLp f 2 ν :=
      (memLp_two_iff_integrable_sq_norm hf).mpr
        (hsize.mono_nonneg (hf.norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hle))
    exact ⟨bound h.measU (fun y => (below (hω y) _ _).1),
      bound h.measV (fun y => (below (hω y) _ _).2.1),
      bound (factor_meas hmω h.measU _) (fun y => (below (hω y) _ _).2.2.1),
      bound (factor_meas hmω h.measV _) (fun y => (below (hω y) _ _).2.2.2)⟩
  · rintro ⟨hu, hv, hx, hz⟩
    have hi {f : Y → E} (h : MemLp f 2 ν) : Integrable (fun y => ‖f y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    refine ⟨hu.aestronglyMeasurable, hv.aestronglyMeasurable, hi hu, ?_⟩
    apply ((((hi hu).add (hi hv)).add (hi hx)).add (hi hz) |>.const_mul 2).mono_nonneg
      (density_meas hmω hu.aestronglyMeasurable hv.aestronglyMeasurable)
    · exact Eventually.of_forall fun y => mul_nonneg (add_nonneg zero_le_one (hω y))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact Eventually.of_forall fun y => (le_add_of_nonneg_left (sq_nonneg ‖u y‖)).trans
      (size_le (hω y) (u y) (v y))

end Damping.Local
