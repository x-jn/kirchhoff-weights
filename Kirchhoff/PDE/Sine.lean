module

public import Kirchhoff.Statement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Real Dirichlet eigenfunctions on the string

The positive frequencies are indexed by ℕ starting at frequency one. The sine and
cosine families have the same normalization for Lebesgue measure on the open
interval. Differentiation exchanges the two families with a frequency factor.
-/

open MeasureTheory Real Set

noncomputable section

namespace Kirchhoff

/-- Cosine family paired with the Dirichlet eigenfunctions by differentiation. -/
def cosine (n : ℕ) (x : ℝ) : ℝ := √(2 / π) * cos (freq n * x)

theorem freq_pos (n : ℕ) : 0 < freq n := by
  unfold freq
  positivity

theorem freq_ne_zero (n : ℕ) : freq n ≠ 0 := (freq_pos n).ne'

theorem freq_injective : Function.Injective freq := by
  intro m n h
  exact Nat.cast_injective (add_right_cancel h : (m : ℝ) = n)

theorem sin_freq_mul_pi (n : ℕ) : sin (freq n * π) = 0 := by
  simpa only [Nat.cast_add, Nat.cast_one, freq] using sin_nat_mul_pi (n + 1)

@[simp] theorem sine_zero (n : ℕ) : sine n 0 = 0 := by simp [sine]

@[simp] theorem sine_pi (n : ℕ) : sine n π = 0 := by simp [sine, sin_freq_mul_pi]

@[fun_prop] theorem continuous_sine (n : ℕ) : Continuous (sine n) := by
  unfold sine
  fun_prop

@[fun_prop] theorem continuous_cosine (n : ℕ) : Continuous (cosine n) := by
  unfold cosine
  fun_prop

@[fun_prop] theorem contDiff_sine (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (sine n) := by
  unfold sine
  fun_prop

@[fun_prop] theorem contDiff_cosine (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (cosine n) := by
  unfold cosine
  fun_prop

theorem abs_sine_le (n : ℕ) (x : ℝ) : |sine n x| ≤ √(2 / π) := by
  rw [sine, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)

theorem abs_cosine_le (n : ℕ) (x : ℝ) : |cosine n x| ≤ √(2 / π) := by
  rw [cosine, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)

theorem memLp_sine (n : ℕ) : MemLp (sine n) 2 (volume.restrict (Ioo 0 π)) := by
  apply MemLp.of_bound (continuous_sine n).aestronglyMeasurable (√(2 / π))
  exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_sine_le n x

theorem memLp_cosine (n : ℕ) : MemLp (cosine n) 2 (volume.restrict (Ioo 0 π)) := by
  apply MemLp.of_bound (continuous_cosine n).aestronglyMeasurable (√(2 / π))
  exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using abs_cosine_le n x

theorem hasDerivAt_sine (n : ℕ) (x : ℝ) :
    HasDerivAt (sine n) (freq n * cosine n x) x := by
  unfold sine cosine
  convert ((hasDerivAt_const_mul (x := x) (freq n)).sin.const_mul (√(2 / π))) using 1
  ring

theorem hasDerivAt_cosine (n : ℕ) (x : ℝ) :
    HasDerivAt (cosine n) (-(freq n * sine n x)) x := by
  unfold sine cosine
  convert ((hasDerivAt_const_mul (x := x) (freq n)).cos.const_mul (√(2 / π))) using 1
  ring

theorem deriv_sine (n : ℕ) : deriv (sine n) = fun x => freq n * cosine n x :=
  funext fun x => (hasDerivAt_sine n x).deriv

theorem deriv_cosine (n : ℕ) : deriv (cosine n) = fun x => -(freq n * sine n x) :=
  funext fun x => (hasDerivAt_cosine n x).deriv

theorem hasDerivAt_deriv_sine (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (sine n)) (-(freq n ^ 2 * sine n x)) x := by
  rw [deriv_sine]
  convert (hasDerivAt_cosine n x).const_mul (freq n) using 1
  ring

theorem deriv_deriv_sine (n : ℕ) :
    deriv (deriv (sine n)) = fun x => -(freq n ^ 2 * sine n x) :=
  funext fun x => (hasDerivAt_deriv_sine n x).deriv

theorem laplacian_sine (n : ℕ) (x : ℝ) : laplacian (sine n) x = freq n ^ 2 * sine n x := by
  rw [laplacian, deriv_deriv_sine, neg_neg]

theorem dirichlet_sine (n : ℕ) :
    sine n 0 = 0 ∧ sine n π = 0 ∧ ∀ x : ℝ, laplacian (sine n) x = freq n ^ 2 * sine n x :=
  ⟨sine_zero n, sine_pi n, laplacian_sine n⟩

private theorem integrableOn_cos_mul (r : ℝ) :
    IntegrableOn (fun x => cos (r * x)) (Ioo 0 π) := by
  have h : Continuous fun x => cos (r * x) := by fun_prop
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem integral_cos_mul {r : ℝ} (hs : sin (r * π) = 0) (hr : r ≠ 0) :
    (∫ x in Ioo 0 π, cos (r * x)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_comp_mul_left cos hr, integral_cos]
  simp [hs]

theorem integral_cosine (n : ℕ) : (∫ x in Ioo 0 π, cosine n x) = 0 := by
  unfold cosine
  rw [integral_const_mul, integral_cos_mul (sin_freq_mul_pi n) (freq_ne_zero n), mul_zero]

private theorem integral_cos_freq_sub (m n : ℕ) :
    (∫ x in Ioo 0 π, cos ((freq m - freq n) * x)) = if m = n then π else 0 := by
  split
  · next h =>
      subst n
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
      simp
  · next h =>
      apply integral_cos_mul _ (sub_ne_zero.mpr (freq_injective.ne h))
      simp [sub_mul, sin_sub, sin_freq_mul_pi]

private theorem integral_cos_freq_add (m n : ℕ) :
    (∫ x in Ioo 0 π, cos ((freq m + freq n) * x)) = 0 := by
  apply integral_cos_mul _ (add_pos (freq_pos m) (freq_pos n)).ne'
  simp [add_mul, sin_add, sin_freq_mul_pi]

theorem integral_sine_mul_sine (m n : ℕ) :
    (∫ x in Ioo 0 π, sine m x * sine n x) = if m = n then 1 else 0 := by
  have product (x : ℝ) : sine m x * sine n x =
      π⁻¹ * (cos ((freq m - freq n) * x) - cos ((freq m + freq n) * x)) := by
    unfold sine
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (by positivity), sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [product]
  rw [integral_const_mul, integral_sub (integrableOn_cos_mul _) (integrableOn_cos_mul _),
    integral_cos_freq_sub, integral_cos_freq_add]
  split <;> simp [pi_ne_zero]

theorem integral_cosine_mul_cosine (m n : ℕ) :
    (∫ x in Ioo 0 π, cosine m x * cosine n x) = if m = n then 1 else 0 := by
  have product (x : ℝ) : cosine m x * cosine n x =
      π⁻¹ * (cos ((freq m - freq n) * x) + cos ((freq m + freq n) * x)) := by
    unfold cosine
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (by positivity), sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [product]
  rw [integral_const_mul, integral_add (integrableOn_cos_mul _) (integrableOn_cos_mul _),
    integral_cos_freq_sub, integral_cos_freq_add]
  split <;> simp [pi_ne_zero]

theorem coeff_sine (m n : ℕ) : coeff (sine m) n = if m = n then 1 else 0 :=
  integral_sine_mul_sine m n

end Kirchhoff
