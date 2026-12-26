module

public import Kirchhoff.Certificate.Jets
public import Kirchhoff.Certificate.Interval
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Real Taylor enclosures for signed steps

All estimates are made at the positive reference length. Coefficients in
the finite sums use the actual signed displacement, so the same proof
covers a negative event correction and the degenerate step of length zero.
-/

open scoped ContDiff
open Set Finset

namespace Kirchhoff.Certificate

variable {f g : ℝ → ℝ} {t h H E : ℝ}

/-- Scaling the displacement down cannot increase a jet's absolute value. -/
theorem abs_jet_le_of_abs_le (hH : |h| ≤ H) (t : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    |jet h t f k| ≤ |jet H t f k| := by
  simp only [jet, abs_div, abs_mul, abs_pow, abs_of_nonneg ((abs_nonneg h).trans hH)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hH k) (abs_nonneg _))
    (abs_nonneg _)

/-- Lagrange remainder for the finite sum of scaled coefficients. The
intermediate point belongs to the closed segment even if the step vanishes. -/
theorem exists_jet_remainder (hf : ContDiff ℝ ∞ f) (t h : ℝ) (n : ℕ) :
    ∃ s ∈ uIcc t (t + h),
      f (t + h) - ∑ k ∈ range (n + 1), jet h t f k = jet h s f (n + 1) := by
  by_cases he : t = t + h
  · have hz : h = 0 := by linarith
    subst h
    refine ⟨t, left_mem_uIcc, ?_⟩
    rw [sum_range_succ']
    simp [jet]
  have hc : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (uIcc t (t + h)) :=
    (hf.of_le (by simp)).contDiffOn
  obtain ⟨s, hs, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he hc
  refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
  have hp : taylorWithinEval f n (uIcc t (t + h)) t (t + h) =
      ∑ k ∈ range (n + 1), jet h t f k := by
    rw [taylor_within_apply]
    refine sum_congr rfl ?_
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (hf.contDiffAt.of_le (by simp)) left_mem_uIcc, add_sub_cancel_left, smul_eq_mul]
    unfold jet
    ring
  rw [← hp, hr, add_sub_cancel_left, jet, mul_comm]

/-- A uniform bound for one scaled derivative controls the step error.
No factor depending on the sign of `h` is needed. -/
theorem jet_remainder_le (hf : ContDiff ℝ ∞ f) (hH : |h| ≤ H) (n : ℕ)
    (hb : ∀ s ∈ uIcc t (t + h), |jet H s f (n + 1)| ≤ E) :
    |f (t + h) - ∑ k ∈ range (n + 1), jet h t f k| ≤ E := by
  obtain ⟨s, hs, hr⟩ := exists_jet_remainder hf t h n
  rw [hr]
  exact (abs_jet_le_of_abs_le hH s f _).trans (hb s hs)

/-- Integral-form update used for both the velocity and the quadrature. -/
theorem sum_jet_eq_initial_add (h t : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), jet h t f k =
      f t + ∑ k ∈ range n, h * jet h t (deriv f) k / ((k : ℝ) + 1) := by
  rw [sum_range_succ', add_comm]
  simp only [jet_succ]
  have hz : jet h t f 0 = f t := by simp [jet]
  rw [hz]

/-- Degree-`n` quadrature including a carried value `I`. The reference
coefficient at order `n` gives a bound after the exact integration factor. -/
theorem integral_jet_remainder_le (hg : ContDiff ℝ ∞ g) (hH : |h| ≤ H) (I : ℝ) (n : ℕ)
    (hb : ∀ s ∈ uIcc t (t + h), |jet H s g n| ≤ E) :
    |(I + ∫ x in t..t + h, g x) -
      (I + ∑ k ∈ range n, h * jet h t g k / ((k : ℝ) + 1))| ≤ H * E / ((n : ℝ) + 1) := by
  let F := fun u => ∫ x in t..u, g x
  have hF' : deriv F = g := funext (fun b => hg.continuous.deriv_integral g t b)
  have hFt : F t = 0 := by simp [F]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv, hF']
    exact ⟨intervalIntegral.differentiable_integral_of_continuous hg.continuous, hg⟩
  have hbound : ∀ s ∈ uIcc t (t + h), |jet H s F (n + 1)| ≤ H * E / ((n : ℝ) + 1) := by
    intro s hs
    have h₀ : 0 ≤ H := (abs_nonneg h).trans hH
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [jet_succ, hF', abs_div, abs_mul, abs_of_nonneg h₀, abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb s hs) h₀) hn
  have hr := jet_remainder_le hF hH n hbound
  rw [sum_jet_eq_initial_add, hF', hFt, zero_add] at hr
  rw [add_sub_add_left_eq_sub]
  exact hr

/-- A single exact real error budget covers every scalar carried in the step. -/
noncomputable def stepError (M : ℝ) : ℝ := 2 ^ 18 * M * (1 / 8) ^ 42

variable {M : ℝ}

/-- Uniform position error from the order-43 bound. -/
theorem pos_remainder (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ 1 / 64) (hM : 1 ≤ M)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s f 43| ≤ 3 * M * (1/8) ^ 43) :
    |f (t + h) - ∑ k ∈ range (42 + 1), jet h t f k| ≤ stepError M := by
  refine (jet_remainder_le hf hh 42 hb).trans ?_
  unfold stepError
  linarith only [hM]

/-- A physical velocity is not scaled by the step length. Its degree-43
jet therefore needs a factor `44/H` applied to the degree-44 position jet. -/
theorem deriv_jet_bound {s : ℝ}
    (hb : |jet (1/64) s f 44| ≤ 3 * M * (1/8) ^ 44) :
    |jet (1/64) s (deriv f) 43| ≤ 3 * M * 44 * (1/8) ^ 44 / (1/64) := by
  rw [show (44 : ℕ) = 43 + 1 from rfl, jet_succ, abs_div, abs_mul] at hb
  norm_num at hb
  linarith only [hb]

/-- Uniform velocity error for a step using the acceleration coefficients. -/
theorem deriv_remainder (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ 1 / 64) (hM : 1 ≤ M)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s f 44| ≤ 3 * M * (1/8) ^ 44) :
    |deriv f (t + h) - (deriv f t +
      ∑ k ∈ range 42, h * jet h t (deriv (deriv f)) k / ((k : ℝ) + 1))| ≤ stepError M := by
  rw [← sum_jet_eq_initial_add]
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  refine (jet_remainder_le hd hh 42 (fun s hs => deriv_jet_bound (hb s hs))).trans ?_
  unfold stepError
  linarith only [hM]

/-- The quadrature accepts even the coarser combinatorial bound `2^18`
for the integrand coefficient after extracting the geometric factor. -/
theorem integral_remainder (hg : ContDiff ℝ ∞ g) (hh : |h| ≤ 1 / 64) (hM : 1 ≤ M)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s g 42| ≤ 2 ^ 18 * (1/8) ^ 42) (I : ℝ) :
    |(I + ∫ x in t..t + h, g x) -
      (I + ∑ k ∈ range 42, h * jet h t g k / ((k : ℝ) + 1))| ≤ stepError M := by
  refine (integral_jet_remainder_le hg hh I 42 hb).trans ?_
  unfold stepError
  norm_num
  linarith only [hM]

/-- The error in integer ticks, rounded upwards by a shift and one extra tick.
Here `m` is the local auxiliary bound in ticks, recomputed for each step. -/
def tail (m : ℤ) : ℤ := m / 2 ^ 108 + 1

/-- The exponent in the integer shift is exactly `3 * 42 - 18`. -/
theorem stepError_ticks (m : ℤ) :
    stepError ((m : ℝ) / unit) * (unit : ℝ) = (m : ℝ) / 2 ^ 108 := by
  unfold stepError
  have hu := unit_pos_real.ne'
  field_simp
  ring

theorem stepError_lt_tail (m : ℤ) : stepError ((m : ℝ) / unit) * (unit : ℝ) < tail m := by
  have hm : m < tail m * 2 ^ 108 :=
    (Int.ediv_lt_iff_lt_mul (by decide : (0 : ℤ) < 2 ^ 108)).mp (lt_add_of_pos_right _ (by decide : (0 : ℤ) < 1))
  rw [stepError_ticks, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 108)]
  have hc := (Int.cast_lt (R := ℝ)).mpr hm
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hc
  norm_num at hc ⊢
  exact hc

variable {m : ℤ} {a : B}

/-- Convert a lower bound of one unit in ticks to real arithmetic. -/
theorem one_le_scaled_of_unit_le (hm : unit ≤ m) : (1 : ℝ) ≤ (m : ℝ) / unit := by
  rw [le_div_iff₀ unit_pos_real, one_mul]
  exact_mod_cast hm

/-- The substep size test controls every displacement in the input ball. -/
theorem B.Mem.abs_le_step (ha : a.Mem h) (hsize : 64 * a.size ≤ unit) :
    |h| ≤ 1 / 64 := by
  have hc : (64 : ℝ) * a.size ≤ unit := by exact_mod_cast hsize
  apply (mul_le_mul_iff_left₀ unit_pos_real).mp
  linarith only [ha.size_le, hc]

/-- Each component used to set the local auxiliary bound is controlled. -/
theorem B.Mem.abs_le_scaled (ha : a.Mem h) (hsize : a.size ≤ m) :
    |h| ≤ (m : ℝ) / unit := by
  rw [le_div_iff₀ unit_pos_real]
  exact ha.size_le.trans (by exact_mod_cast hsize)

theorem B.Mem.inflate_tail {x y : ℝ} (ha : a.Mem x)
    (he : |y - x| ≤ stepError ((m : ℝ) / unit)) : (a.inflate (tail m)).Mem y :=
  ha.inflate ((mul_le_mul_of_nonneg_right he unit_pos_real.le).trans (stepError_lt_tail m).le)

/-- Soundness of the position update with the common integer radius. -/
theorem mem_pos_step (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ 1 / 64) (hm : unit ≤ m)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s f 43| ≤ 3 * ((m : ℝ) / unit) * (1/8) ^ 43)
    (ha : a.Mem (∑ k ∈ range (42 + 1), jet h t f k)) :
    (a.inflate (tail m)).Mem (f (t + h)) :=
  ha.inflate_tail (pos_remainder hf hh (one_le_scaled_of_unit_le hm) hb)

/-- Soundness of the physical derivative update with the common integer radius. -/
theorem mem_deriv_step (hf : ContDiff ℝ ∞ f) (hh : |h| ≤ 1 / 64) (hm : unit ≤ m)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s f 44| ≤ 3 * ((m : ℝ) / unit) * (1/8) ^ 44)
    (ha : a.Mem (deriv f t +
      ∑ k ∈ range 42, h * jet h t (deriv (deriv f)) k / ((k : ℝ) + 1))) :
    (a.inflate (tail m)).Mem (deriv f (t + h)) :=
  ha.inflate_tail (deriv_remainder hf hh (one_le_scaled_of_unit_le hm) hb)

/-- Soundness of the quadrature with an arbitrary incoming integral value. -/
theorem mem_integral_step (hg : ContDiff ℝ ∞ g) (hh : |h| ≤ 1 / 64) (hm : unit ≤ m)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s g 42| ≤ 2 ^ 18 * (1/8) ^ 42) {I : ℝ}
    (ha : a.Mem (I + ∑ k ∈ range 42, h * jet h t g k / ((k : ℝ) + 1))) :
    (a.inflate (tail m)).Mem (I + ∫ x in t..t + h, g x) :=
  ha.inflate_tail (integral_remainder hg hh (one_le_scaled_of_unit_le hm) hb I)

/-- In particular, integrals anchored at a fixed time accumulate without
restarting the quadrature at each substep, in either time orientation. -/
theorem mem_integral_step_from (hg : ContDiff ℝ ∞ g) (hh : |h| ≤ 1 / 64) (hm : unit ≤ m)
    (hb : ∀ s ∈ uIcc t (t + h), |jet (1/64) s g 42| ≤ 2 ^ 18 * (1/8) ^ 42) {s₀ : ℝ}
    (ha : a.Mem ((∫ x in s₀..t, g x) +
       ∑ k ∈ range 42, h * jet h t g k / ((k : ℝ) + 1))) :
    (a.inflate (tail m)).Mem (∫ x in s₀..t + h, g x) := by
  have hu := mem_integral_step hg hh hm hb ha
  rw [intervalIntegral.integral_add_adjacent_intervals (hg.continuous.intervalIntegrable _ _)
    (hg.continuous.intervalIntegrable _ _)] at hu
  exact hu

end Kirchhoff.Certificate
