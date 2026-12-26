module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering physical transfers from reduced transfers

A fixed normalization node `b` serves for both a past and a future band.
The cost function contains the damping coefficient times the duration in
the time unit of that step.
-/

noncomputable section
namespace Damping.Transfer

open Finset

def logScale (cost : ℕ → ℝ) (b s : ℕ) : ℝ :=
  (∑ j ∈ range b, cost j) - ∑ j ∈ range s, cost j

def scale (cost : ℕ → ℝ) (b s : ℕ) := Real.exp (logScale cost b s)

variable {d d' D D' Δ : ℕ → ℝ} {b s : ℕ}

@[simp] theorem scale_self : scale d b b = 1 := by
  simp [scale, logScale]

theorem scale_pos : 0 < scale d b s := Real.exp_pos _

theorem scale_succ : scale d b (s+1) = Real.exp (-d s) * scale d b s := by
  unfold scale logScale
  rw [← Real.exp_add, sum_range_succ]
  congr 1
  ring

theorem scale_past (h : s ≤ b) : scale d b s = Real.exp (∑ j ∈ Ico s b, d j) := by
  rw [sum_Ico_eq_sub d h]
  rfl

theorem scale_future (h : b ≤ s) : scale d b s = Real.exp (-(∑ j ∈ Ico b s, d j)) := by
  rw [sum_Ico_eq_sub d h, neg_sub]
  rfl

theorem scale_future_le_one (h : b ≤ s) (hd : ∀ j ∈ Ico b s, 0 ≤ d j) :
    scale d b s ≤ 1 := by
  rw [scale_future h, Real.exp_le_one_iff, neg_nonpos]
  exact sum_nonneg hd

theorem one_le_scale_past (h : s ≤ b) (hd : ∀ j ∈ Ico s b, 0 ≤ d j) :
    1 ≤ scale d b s := by
  rw [scale_past h]
  exact Real.one_le_exp (sum_nonneg hd)

theorem scale_past_le {A : ℝ} (h : s ≤ b) (hd : ∑ j ∈ Ico s b, d j ≤ A) :
    scale d b s ≤ Real.exp A := by
  rw [scale_past h]
  exact Real.exp_le_exp.2 hd

/-- The exponential is 1-Lipschitz after division by the larger endpoint value. -/
theorem abs_exp_sub_exp (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a-b| := by
  have aux (u v : ℝ) : Real.exp u - Real.exp v ≤ Real.exp u * (u-v) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, show u + (v-u) = v by ring] at hh
    linarith
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 h)), neg_sub,
      max_eq_right (Real.exp_le_exp.2 h), abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact aux b a
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), max_eq_left (Real.exp_le_exp.2 h),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact aux a b

/-- Only the steps strictly between a node and its normalization endpoint matter. -/
theorem scale_diff_bound (he : ∀ j ∈ Ico (min s b) (max s b), |d j - d' j| ≤ Δ j) :
    |scale d b s - scale d' b s| ≤
      max (scale d b s) (scale d' b s) * ∑ j ∈ Ico (min s b) (max s b), Δ j := by
  refine (abs_exp_sub_exp _ _).trans (mul_le_mul_of_nonneg_left ?_
    (le_max_of_le_left (Real.exp_pos _).le))
  have hb : |(∑ j ∈ Ico (min s b) (max s b), d j) -
      ∑ j ∈ Ico (min s b) (max s b), d' j| ≤ ∑ j ∈ Ico (min s b) (max s b), Δ j := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  unfold logScale
  rcases le_total s b with h|h
  · simpa only [min_eq_left h, max_eq_right h, sum_Ico_eq_sub _ h] using hb
  · rw [min_eq_right h, max_eq_left h, sum_Ico_eq_sub d h, sum_Ico_eq_sub d' h] at hb
    rw [min_eq_right h, max_eq_left h, ← abs_neg, neg_sub]
    convert hb using 2
    ring

/-- Estimate for two paths with a fixed frequency and damping profile. -/
theorem scale_duration_bound {C : ℝ}
    (hd : ∀ j ∈ Ico (min s b) (max s b), 0 ≤ d j)
    (hD : ∀ j ∈ Ico (min s b) (max s b), |D j - D' j| ≤ C * Δ j) :
    |scale (fun j => d j*D j) b s - scale (fun j => d j*D' j) b s| ≤
      max (scale (fun j => d j*D j) b s) (scale (fun j => d j*D' j) b s) *
        (C * ∑ j ∈ Ico (min s b) (max s b), d j * Δ j) := by
  rw [mul_sum]
  refine scale_diff_bound ?_
  intro j hj
  rw [← mul_sub, abs_mul, abs_of_nonneg (hd j hj), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hD j hj) (hd j hj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A reduced trajectory, normalized at b, gives the physical trajectory.
This identity is valid on either side of b. -/
theorem scaled_step {T : E →ₗ[ℝ] E} {z z' : E} (hz : z' = T z) :
    scale d b (s+1) • z' = Real.exp (-d s) • T (scale d b s • z) := by
  rw [scale_succ, hz, map_smul, mul_smul]

theorem scaled_norm (z : E) : ‖scale d b s • z‖ = scale d b s * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos scale_pos]

/-- Separate the change in the scalar attenuation and in the reduced vector. -/
theorem scaled_diff (z z' : E) (he : ∀ j ∈ Ico (min s b) (max s b), |d j - d' j| ≤ Δ j) :
    ‖scale d b s • z - scale d' b s • z'‖ ≤
      max (scale d b s) (scale d' b s) *
        (‖z-z'‖ + (∑ j ∈ Ico (min s b) (max s b), Δ j) * ‖z'‖) := by
  rw [show scale d b s • z - scale d' b s • z' =
      scale d b s • (z-z') + (scale d b s - scale d' b s) • z' by
        rw [smul_sub, sub_smul, sub_add_sub_cancel], mul_add, ← mul_assoc _ (∑ j ∈ Ico (min s b) (max s b), Δ j)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [scaled_norm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (scale_diff_bound he) (norm_nonneg _)

end Damping.Transfer
