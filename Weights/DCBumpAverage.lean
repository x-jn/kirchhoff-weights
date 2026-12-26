module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Centered averages and their derivatives

A positive averaging radius buys one continuous derivative at the price
of its reciprocal. Derivatives of lower order do not grow.
-/

noncomputable section

namespace Kirchhoff.Weights.DCBump

open Set MeasureTheory
open scoped ContDiff

def avg (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in x - a..x + a, f t) / (2 * a)

variable {a C : ℝ} {f : ℝ → ℝ}

theorem avg_hasDerivAt (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (avg a f) ((f (x+a) - f (x-a)) / (2*a)) x := by
  have h₁ := (hf.integral_hasStrictDerivAt 0 (x+a)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const a)
  have h₂ := (hf.integral_hasStrictDerivAt 0 (x-a)).hasDerivAt.comp x
    ((hasDerivAt_id' x).sub_const a)
  have ha : avg a f = fun y =>
      ((∫ t in 0..y+a, f t) - ∫ t in 0..y-a, f t) / (2*a) := by
    ext y
    rw [avg, intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [ha]
  simpa only [Function.comp_def, Pi.sub_apply, mul_one] using! (h₁.sub h₂).div_const (2*a)

theorem avg_continuous (hf : Continuous f) (a : ℝ) : Continuous (avg a f) :=
  continuous_iff_continuousAt.mpr (fun x => (avg_hasDerivAt hf a x).continuousAt)

theorem avg_periodic {T : ℝ} (hf : Function.Periodic f T) (a : ℝ) :
    Function.Periodic (avg a f) T := by
  intro x
  unfold avg
  rw [show x + T - a = x - a + T by ring, add_right_comm x T a,
      ← intervalIntegral.integral_comp_add_right]
  simp_rw [hf _]

theorem avg_odd (hf : ∀ x, f (-x) = -f x) (a x : ℝ) :
    avg a f (-x) = -avg a f x := by
  unfold avg
  rw [show -x - a = -(x + a) by ring, show -x + a = -(x - a) by ring,
      ← intervalIntegral.integral_comp_neg]
  simp_rw [hf, intervalIntegral.integral_neg, neg_div]

theorem avg_plateau {x c : ℝ} (ha : 0 < a)
    (h : ∀ y, |y - x| ≤ a → f y = c) : avg a f x = c := by
  have he : EqOn f (fun _ => c) (uIcc (x-a) (x+a)) := by
    rw [uIcc_of_le (by linarith)]
    intro y hy
    exact h y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [avg, intervalIntegral.integral_congr he, intervalIntegral.integral_const,
      smul_eq_mul, div_eq_iff (by positivity)]
  ring

theorem avg_bound_local (ha : 0 < a) (x : ℝ)
    (h : ∀ y, |y - x| ≤ a → |f y| ≤ C) : |avg a f x| ≤ C := by
  have hu : ∀ y ∈ uIoc (x-a) (x+a), ‖f y‖ ≤ C := by
    rw [uIoc_of_le (by linarith)]
    intro y hy
    rw [Real.norm_eq_abs]
    exact h y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [avg, abs_div, abs_of_pos (show 0 < 2*a by positivity), div_le_iff₀ (by positivity)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rwa [Real.norm_eq_abs, show x + a - (x - a) = 2*a by ring,
    abs_of_pos (show 0 < 2*a by positivity)] at hi

theorem avg_bound (ha : 0 < a) (h : ∀ y, |f y| ≤ C) (x : ℝ) :
    |avg a f x| ≤ C :=
  avg_bound_local ha x (fun y _ => h y)

theorem avg_difference (ha : 0 < a) (hf : Differentiable ℝ f)
    (hC : 0 ≤ C) (h : ∀ y, |deriv f y| ≤ C) (x : ℝ) :
    |avg a f x - f x| ≤ C * a := by
  have hl : ∀ y, |y-x| ≤ a → |f y - f x| ≤ C * a := by
    intro y hy
    have hs := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z (_ : z ∈ (Set.univ : Set ℝ)) => hf z)
      (fun z _ => by rw [Real.norm_eq_abs]; exact h z)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ y)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hy hC)
  have he : avg a (fun y => f y - f x) x = avg a f x - f x := by
    rw [avg, avg, intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        smul_eq_mul]
    field_simp
    ring
  rw [← he]
  exact avg_bound_local ha x hl

theorem iteratedDeriv_avg {n : ℕ} (hf : ContDiff ℝ n f) (a : ℝ)
    (p : ℕ) (hp : p ≤ n) :
    iteratedDeriv p (avg a f) = avg a (iteratedDeriv p f) := by
  obtain ⟨hc,hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hf
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih (by omega), iteratedDeriv_succ]
    ext x
    have hcp := hc (p+1) hp
    rw [iteratedDeriv_succ] at hcp
    rw [(avg_hasDerivAt (hc p (by omega)) a x).deriv, avg,
        intervalIntegral.integral_deriv_eq_sub
          (fun z _ => hd p (by omega) z)
          (hcp.intervalIntegrable _ _)]

theorem top_deriv_avg {n : ℕ} (hf : ContDiff ℝ n f) (a : ℝ) :
    iteratedDeriv (n+1) (avg a f) =
      fun x => (iteratedDeriv n f (x+a) - iteratedDeriv n f (x-a)) / (2*a) := by
  rw [iteratedDeriv_succ, iteratedDeriv_avg hf a n le_rfl]
  exact funext (fun x => (avg_hasDerivAt
    ((contDiff_nat_iff_iteratedDeriv.mp hf).1 n le_rfl) a x).deriv)

theorem avg_contDiff {n : ℕ} (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ (n+1 : ℕ) (avg a f) := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp hf).1
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro p hp
    rcases eq_or_lt_of_le hp with rfl | h
    · rw [top_deriv_avg hf]
      have h₀ := hc n le_rfl
      exact ((h₀.comp (continuous_id'.add continuous_const)).sub
        (h₀.comp (continuous_id'.sub continuous_const))).div_const _
    · rw [iteratedDeriv_avg hf a p (by omega)]
      exact avg_continuous (hc p (by omega)) _
  · intro p hp
    rw [iteratedDeriv_avg hf a p (by omega)]
    exact fun x => (avg_hasDerivAt (hc p (by omega)) a x).differentiableAt

theorem top_bound_avg {n : ℕ} (hf : ContDiff ℝ n f) (ha : 0 < a)
    (h : ∀ y, |iteratedDeriv n f y| ≤ C) (x : ℝ) :
    |iteratedDeriv (n+1) (avg a f) x| ≤ C / a := by
  rw [top_deriv_avg hf, abs_div, abs_of_pos (show 0 < 2*a by positivity)]
  refine (div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (h (x+a)) (h (x-a)))) (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

end Kirchhoff.Weights.DCBump
