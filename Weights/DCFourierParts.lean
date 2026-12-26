module

public import Kirchhoff.SpatialGevrey.Inverse
public import Kirchhoff.PDE.Topology
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Fourier estimates at every integer order

The boundary terms vanish at the *even* derivatives of the odd extension.
For an odd order one last integration gives a cosine coefficient. This
keeps the stated derivative order even when adjacent weights vary widely.
-/

noncomputable section
namespace Kirchhoff.Weights

open MeasureTheory Real Set Filter SpatialGevrey
open scoped ContDiff

variable {F : ℝ → ℝ}

private theorem smoothIterated (hF : ContDiff ℝ ∞ F) (p : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv p F) := by
  induction p with
  | zero => simpa using hF
  | succ p ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

/-- Integrating by parts twice per step, with exactly the normalized
sine coefficients of the Dirichlet operator. -/
theorem dc_even_coeff (hF : ContDiff ℝ ∞ F) (hc : Compatible F) (n k : ℕ) :
    |coeff (iteratedDeriv (2*k) F) n| = freq n ^ (2*k) * |coeff F n| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hL := coeff_laplacian
      ((smoothIterated hF (2*k)).contDiffOn.of_le (by norm_cast : (2:ℕ∞ω) ≤ ∞))
      (hc k).1 (hc k).2 n
    have he : coeff (laplacian (iteratedDeriv (2*k) F)) n =
        -coeff (iteratedDeriv (2*k+2) F) n := by
      unfold coeff
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x _
      simp only [laplacian, neg_mul, iteratedDeriv_succ]
    rw [he] at hL
    have h := congrArg abs hL
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (freq n)), ih] at h
    rw [Nat.mul_succ, h, pow_add]
    ring

private theorem coeff_cosine_deriv (hF : ContDiff ℝ ∞ F)
    (h₀ : F 0 = 0) (hπ : F π = 0) (n : ℕ) :
    (∫ x in Ioo 0 π, deriv F x * cosine n x) = freq n * coeff F n := by
  have h := integral_mul_laplacian
    (hF.contDiffOn.of_le (by norm_cast : (1:ℕ∞ω) ≤ ∞))
    (contDiff_sine n).contDiffOn h₀ hπ
  apply mul_left_cancel₀ (freq_ne_zero n)
  rw [← mul_assoc, ← sq, coeff, ← integral_const_mul, ← integral_const_mul]
  simp only [laplacian_sine, deriv_sine, mul_left_comm (F _) (freq n ^ 2),
    mul_left_comm (deriv F _) (freq n)] at h
  exact h.symm

/-- Odd orders use the companion cosine family. -/
theorem dc_odd_coeff (hF : ContDiff ℝ ∞ F) (hc : Compatible F) (n k : ℕ) :
    |∫ x in Ioo 0 π, iteratedDeriv (2*k+1) F x * cosine n x| =
      freq n ^ (2*k+1) * |coeff F n| := by
  rw [iteratedDeriv_succ, coeff_cosine_deriv (smoothIterated hF _) (hc k).1 (hc k).2,
    abs_mul, abs_of_pos (freq_pos n), dc_even_coeff hF hc, pow_succ]
  ring

/-- The constant is independent of the derivative order. -/
theorem dc_coeff_order_bound (hF : ContDiff ℝ ∞ F) (hc : Compatible F) (n p : ℕ)
    {D : ℝ} (hD : ∀ x ∈ Icc 0 π, |iteratedDeriv p F x| ≤ D) :
    freq n ^ p * |coeff F n| ≤ D * √(2/π) * π := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, p = 2*k ∨ p = 2*k+1 := ⟨p/2, by omega⟩
  · rw [← dc_even_coeff hF hc]
    exact integral_bound n hD
  · rw [← dc_odd_coeff hF hc]
    have hv : volume (Ioo 0 π) < ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have he := norm_setIntegral_le_of_norm_le_const
      (f := fun x => iteratedDeriv (2*k+1) F x * cosine n x) (C := D * √(2/π)) hv (by
        intro x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hD x (Ioo_subset_Icc_self hx)) (abs_cosine_le n x)
          (abs_nonneg _) ((abs_nonneg _).trans (hD x (Ioo_subset_Icc_self hx))))
    simpa only [Real.norm_eq_abs, Real.volume_real_Ioo, sub_zero, max_eq_left pi_pos.le] using he

/-- Pointwise agreement including the endpoints, for a continuous datum. -/
theorem dc_sineSeries_eqOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π))
    (ha : Moments (coeff f)) :
    EqOn (sineSeries (coeff f)) f (Icc 0 π) := by
  have h := ha.extension (Dirichlet.memLp_of_continuousOn hf)
  apply Measure.eqOn_Icc_of_ae_eq volume pi_pos.ne _ h.smooth.continuous.continuousOn hf
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact h.agrees

end Kirchhoff.Weights
