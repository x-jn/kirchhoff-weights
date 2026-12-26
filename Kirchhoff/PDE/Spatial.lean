module

public import Kirchhoff.PDE.Series
public import Kirchhoff.PDE.Sine
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Spatial reconstruction of the Dirichlet string

For an absolutely summable sequence of weighted displacements, the first
derivative series converges uniformly. One more frequency weight gives the
second derivative. Orthogonality and dominated convergence identify all
coefficients and both parts of the energy on the open interval.
-/

noncomputable section

open MeasureTheory Real Set

namespace Kirchhoff

/-- The paired cosine series has no constant term. -/
def cosineSeries (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, a n * cosine n x

private structure TrigFamily (e : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ n, Continuous (e n)
  bound : ∀ n x, |e n x| ≤ √(2 / π)
  orth : ∀ m n, (∫ x in Ioo 0 π, e m x * e n x) = if m = n then 1 else 0

private theorem sineFamily : TrigFamily sine :=
  ⟨continuous_sine, abs_sine_le, integral_sine_mul_sine⟩

private theorem cosineFamily : TrigFamily cosine :=
  ⟨continuous_cosine, abs_cosine_le, integral_cosine_mul_cosine⟩

namespace TrigFamily

variable {e : ℕ → ℝ → ℝ} {a : ℕ → ℝ}

private theorem term_bound (he : TrigFamily e) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖a n * e n x‖ ≤ |a n| * √(2 / π) := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (he.bound n x) (abs_nonneg _)

private theorem summable (he : TrigFamily e) (ha : Summable a) (x : ℝ) :
    Summable (fun n => a n * e n x) :=
  (ha.abs.mul_right _).of_norm_bounded fun n => he.term_bound a n x

private theorem continuous_series (he : TrigFamily e) (ha : Summable a) :
    Continuous (fun x => ∑' n, a n * e n x) :=
  continuous_tsum (fun n => continuous_const.mul (he.continuous n))
    (ha.abs.mul_right _) (he.term_bound a)

private theorem memLp (he : TrigFamily e) (ha : Summable a) :
    MemLp (fun x => ∑' n, a n * e n x) 2 (volume.restrict (Ioo 0 π)) := by
  apply MemLp.of_bound (he.continuous_series ha).aestronglyMeasurable
    (∑' n, |a n| * √(2 / π))
  apply Filter.Eventually.of_forall
  intro x
  have hs := (he.summable ha x).norm
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => he.term_bound a n x) (ha.abs.mul_right _))

/-- Integration against a continuous test function can be done term by term. -/
private theorem pairing (he : TrigFamily e) (ha : Summable a) {g : ℝ → ℝ}
    (hg : Continuous g) :
    HasSum (fun n => a n * ∫ x in Ioo 0 π, e n x * g x)
      (∫ x in Ioo 0 π, (∑' n, a n * e n x) * g x) := by
  have h := ha.abs.mul_right (√(2 / π))
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun n x => |a n| * √(2 / π) * ‖g x‖) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · exact (continuous_const.mul ((he.continuous n).mul hg)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right (he.term_bound a n x) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun x => h.mul_right ‖g x‖
  · simp_rw [tsum_mul_right]
    exact (continuous_const.mul hg.norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · apply Filter.Eventually.of_forall
    intro x
    exact ((he.summable ha x).hasSum.mul_right (g x)).congr_fun fun n =>
      (mul_assoc (a n) (e n x) (g x)).symm

private theorem coefficient (he : TrigFamily e) (ha : Summable a) (m : ℕ) :
    (∫ x in Ioo 0 π, (∑' n, a n * e n x) * e m x) = a m := by
  apply (he.pairing ha (he.continuous m)).unique
  refine (hasSum_ite_eq m (a m)).congr_fun fun n => ?_
  rw [he.orth]
  split <;> simp_all

private theorem square (he : TrigFamily e) (ha : Summable a) :
    HasSum (fun n => a n ^ 2) (∫ x in Ioo 0 π, (∑' n, a n * e n x) ^ 2) := by
  simp only [sq]
  apply (he.pairing ha (he.continuous_series ha)).congr_fun
  intro n
  rw [show (∫ x in Ioo 0 π, e n x * (∑' m, a m * e m x)) = a n by
    simp_rw [mul_comm (e n _) _]
    exact he.coefficient ha n]

end TrigFamily

variable {a : ℕ → ℝ}

theorem summable_div_freq (ha : Summable a) : Summable (fun n => a n / freq n) := by
  apply ha.abs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (freq_pos n)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem summable_sineSeries (ha : Summable a) (x : ℝ) :
    Summable (fun n => a n * sine n x) :=
  sineFamily.summable ha x

theorem summable_cosineSeries (ha : Summable a) (x : ℝ) :
    Summable (fun n => a n * cosine n x) :=
  cosineFamily.summable ha x

theorem continuous_sineSeries (ha : Summable a) : Continuous (sineSeries a) :=
  sineFamily.continuous_series ha

theorem continuous_cosineSeries (ha : Summable a) : Continuous (cosineSeries a) :=
  cosineFamily.continuous_series ha

theorem memLp_sineSeries (ha : Summable a) :
    MemLp (sineSeries a) 2 (volume.restrict (Ioo 0 π)) :=
  sineFamily.memLp ha

theorem memLp_displacement (ha : Summable a) :
    MemLp (displacement a) 2 (volume.restrict (Ioo 0 π)) :=
  memLp_sineSeries (summable_div_freq ha)

theorem coeff_sineSeries (ha : Summable a) (n : ℕ) :
    coeff (sineSeries a) n = a n :=
  sineFamily.coefficient ha n

theorem coeff_displacement (ha : Summable a) (n : ℕ) :
    coeff (displacement a) n = a n / freq n :=
  coeff_sineSeries (summable_div_freq ha) n

theorem freq_mul_coeff_displacement (ha : Summable a) (n : ℕ) :
    freq n * coeff (displacement a) n = a n := by
  rw [coeff_displacement ha, mul_div_cancel₀ _ (freq_ne_zero n)]

@[simp] theorem displacement_zero (a : ℕ → ℝ) : displacement a 0 = 0 := by
  simp [displacement, sineSeries]

@[simp] theorem displacement_pi (a : ℕ → ℝ) : displacement a π = 0 := by
  simp [displacement, sineSeries]

theorem hasDerivAt_displacement (ha : Summable a) (x : ℝ) :
    HasDerivAt (displacement a) (cosineSeries a x) x := by
  refine hasDerivAt_tsum (g := fun n y => (a n / freq n) * sine n y)
    (g' := fun n y => a n * cosine n y) (ha.abs.mul_right _)
    (fun n y => ?_) (cosineFamily.term_bound a)
    (summable_sineSeries (summable_div_freq ha) 0) x
  simpa only [← mul_assoc, div_mul_cancel₀ _ (freq_ne_zero n)] using
    (hasDerivAt_sine n y).const_mul (a n / freq n)

theorem deriv_displacement (ha : Summable a) :
    deriv (displacement a) = cosineSeries a :=
  funext fun x => (hasDerivAt_displacement ha x).deriv

theorem hasDerivAt_cosineSeries (ha : Summable a)
    (hfa : Summable (fun n => freq n * a n)) (x : ℝ) :
    HasDerivAt (cosineSeries a) (-sineSeries (fun n => freq n * a n) x) x := by
  rw [sineSeries, ← tsum_neg]
  refine hasDerivAt_tsum (g := fun n y => a n * cosine n y)
    (g' := fun n y => -(freq n * a n * sine n y)) (hfa.abs.mul_right (√(2 / π)))
    (fun n y => ?_) (fun n y => ?_) (summable_cosineSeries ha 0) x
  · simpa only [mul_neg, ← mul_assoc, mul_comm (a n) (freq n)] using
      (hasDerivAt_cosine n y).const_mul (a n)
  · rw [norm_neg]
    exact sineFamily.term_bound (fun n => freq n * a n) n y

theorem hasDerivAt_deriv_displacement (ha : Summable a)
    (hfa : Summable (fun n => freq n * a n)) (x : ℝ) :
    HasDerivAt (deriv (displacement a)) (-sineSeries (fun n => freq n * a n) x) x := by
  rw [deriv_displacement ha]
  exact hasDerivAt_cosineSeries ha hfa x

theorem laplacian_displacement (ha : Summable a)
    (hfa : Summable (fun n => freq n * a n)) (x : ℝ) :
    laplacian (displacement a) x = sineSeries (fun n => freq n * a n) x := by
  rw [laplacian, (hasDerivAt_deriv_displacement ha hfa x).deriv, neg_neg]

theorem integrableOn_sineSeries_sq (ha : Summable a) :
    IntegrableOn (fun x => sineSeries a x ^ 2) (Ioo 0 π) :=
  ((continuous_sineSeries ha).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem integrableOn_deriv_displacement_sq (ha : Summable a) :
    IntegrableOn (fun x => deriv (displacement a) x ^ 2) (Ioo 0 π) := by
  rw [deriv_displacement ha]
  exact ((continuous_cosineSeries ha).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem hasSum_sineSeries_sq (ha : Summable a) :
    HasSum (fun n => a n ^ 2) (∫ x in Ioo 0 π, sineSeries a x ^ 2) :=
  sineFamily.square ha

theorem integral_sineSeries_sq (ha : Summable a) :
    (∫ x in Ioo 0 π, sineSeries a x ^ 2) = ∑' n, a n ^ 2 :=
  (hasSum_sineSeries_sq ha).tsum_eq.symm

theorem hasSum_strain_displacement (ha : Summable a) :
    HasSum (fun n => a n ^ 2) (strain (displacement a)) := by
  rw [strain, deriv_displacement ha]
  exact cosineFamily.square ha

theorem strain_displacement (ha : Summable a) :
    strain (displacement a) = ∑' n, a n ^ 2 :=
  (hasSum_strain_displacement ha).tsum_eq.symm

end Kirchhoff
