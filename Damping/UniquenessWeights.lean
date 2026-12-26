module

public import Damping.LocalDefs
public import Damping.ModalBasic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Weighted difference energy

The factor reciprocal to the graph weight permits the difference of
two strains to be controlled without one extra frequency moment.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.Local.Uniqueness

variable {E : Type*} [NormedAddCommGroup E]
  {μ ω c d B M F Q : ℝ} {x w v : E}

/-- Density of the low-order energy of a difference of two modes. -/
def low (ω c : ℝ) (x v : E) : ℝ := Modal.energy c x v / (1 + ω)

lemma low_nonneg (hω : 0 ≤ ω) (hc : 0 ≤ c) (x v : E) : 0 ≤ low ω c x v :=
  div_nonneg (Modal.energy_nonneg hc x v) (by positivity)

/-- Pointwise weighted Cauchy inequality before integration in the spectrum. -/
lemma strain_gap_sq (hω : 0 ≤ ω) (hμ : 0 < μ) (hc : μ ≤ c)
    (hx : (1 + ω) * ‖x‖ ^ 2 ≤ B * Q) (hw : (1 + ω) * ‖w‖ ^ 2 ≤ B * Q) :
    μ * (‖x‖ ^ 2 - ‖w‖ ^ 2) ^ 2 ≤ low ω c (x - w) v * (4 * (B * Q)) := by
  have hω' : 0 < 1 + ω := by positivity
  have hnorm : (‖x‖ - ‖w‖) ^ 2 ≤ ‖x - w‖ ^ 2 :=
    sq_le_sq.mpr ((abs_norm_sub_norm_le x w).trans (le_abs_self _))
  have hsum : (1 + ω) * (‖x‖ + ‖w‖) ^ 2 ≤ 4 * (B * Q) := by
    linarith only [hx, hw, mul_nonneg hω'.le (sq_nonneg (‖x‖ - ‖w‖))]
  calc
    _ = μ * (‖x‖ - ‖w‖) ^ 2 * (‖x‖ + ‖w‖) ^ 2 := by ring
    _ ≤ μ * ‖x - w‖ ^ 2 * (‖x‖ + ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hμ.le) (sq_nonneg _)
    _ ≤ Modal.energy c (x - w) v * (‖x‖ + ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_right (Modal.energy_ge hc _ _) (sq_nonneg _)
    _ = low ω c (x - w) v * ((1 + ω) * (‖x‖ + ‖w‖) ^ 2) := by
      unfold low
      rw [← mul_assoc, div_mul_cancel₀ _ hω'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (low_nonneg hω (hμ.le.trans hc) _ _)

/-- Plugging the bound on the low-order energy into the strain gap. -/
lemma strain_gap (hω : 0 ≤ ω) (hμ : 0 < μ) (hc : μ ≤ c)
    (hx : (1 + ω) * ‖x‖ ^ 2 ≤ B * Q) (hw : (1 + ω) * ‖w‖ ^ 2 ≤ B * Q)
    (hl : low ω c (x - w) v ≤ M * F * Q) :
    (‖x‖ ^ 2 - ‖w‖ ^ 2) ^ 2 ≤ (4 * B * M / μ * F) * Q ^ 2 := by
  have hp : 0 ≤ B * Q := (mul_nonneg (by positivity) (sq_nonneg _)).trans hx
  have h := (strain_gap_sq (v := v) hω hμ hc hx hw).trans
    (mul_le_mul_of_nonneg_right hl (mul_nonneg (by norm_num) hp))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith only [h]

variable [NormedSpace ℝ E]

/-- The forcing costs two powers of the frequency. One is absorbed by the
low-order energy, the other by the initial graph density. -/
lemma forcing (hω : 0 ≤ ω) (hw : (1 + ω) * ‖w‖ ^ 2 ≤ B * Q)
    (c d : ℝ) :
    ‖(-(ω * (c - d))) • w‖ ^ 2 ≤ ((1 + ω) * (B * Q)) * (c - d) ^ 2 := by
  rw [norm_smul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  have hh : ω ^ 2 ≤ (1 + ω) ^ 2 := by nlinarith only [hω]
  calc
    _ = (ω ^ 2 * ‖w‖ ^ 2) * (c - d) ^ 2 := by ring
    _ ≤ ((1 + ω) ^ 2 * ‖w‖ ^ 2) * (c - d) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      rw [sq (1 + ω), mul_assoc (1 + ω)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (sq_nonneg _)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {f q : Y → ℝ}

/-- A scalar version of the weighted integral estimate. Both integrals are
finite by assumption, even when the spectral measure is not σ-finite. -/
lemma integral_sq_bound (hf : Integrable f ν) (hq : Integrable q ν)
    (hq₀ : 0 ≤ᵐ[ν] q) (hM : 0 ≤ M)
    (h : ∀ᵐ y ∂ν, (f y) ^ 2 ≤ M * (q y) ^ 2) :
    (∫ y, f y ∂ν) ^ 2 ≤ M * (∫ y, q y ∂ν) ^ 2 := by
  have hh : ∀ᵐ y ∂ν, ‖f y‖ ≤ Real.sqrt M * q y := by
    filter_upwards [h, hq₀] with y hy hy₀
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hy₀)
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hM]
    exact hy
  have hin := (norm_integral_le_integral_norm (μ := ν) f).trans
    (integral_mono_ae hf.norm (hq.const_mul (Real.sqrt M)) hh)
  rw [integral_const_mul, Real.norm_eq_abs] at hin
  have hs := pow_le_pow_left₀ (abs_nonneg _) hin 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hM] at hs

end Damping.Local.Uniqueness
