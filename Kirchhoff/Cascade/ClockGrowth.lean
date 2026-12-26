module

public import Kirchhoff.Cascade.Growth
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Estimates on the integer waiting clock

The index `J` is chosen after fixing the exponential growth rate. Increasing
it adds a quadratic term, keeping the exponential tail uniform in `J`.
-/

noncomputable section

namespace Kirchhoff.Cascade.Gaussian

open Real Filter
open scoped Topology

set_option linter.concreteInstances false

variable [Growth] {J : ℕ}

theorem H_eq (J j : ℕ) :
    H J j = ((J : ℝ) + j)^2 + (⌈exp (Growth.rate * j)⌉₊ : ℝ) := by
  simp only [H, waitBase, Nat.cast_add, Nat.cast_pow]

theorem H_sq_le (J j : ℕ) : ((J : ℝ) + j)^2 ≤ H J j := by
  rw [H_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem H_exp_le (J j : ℕ) : exp (Growth.rate * j) ≤ H J j := by
  rw [H_eq]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem H_nonneg (J j : ℕ) : 0 ≤ H J j := (exp_nonneg _).trans (H_exp_le _ _)

theorem H_one_le (hJ : 1 ≤ J) (j : ℕ) : 1 ≤ H J j := by
  have h : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  exact (one_le_pow₀ (n := 2) (h.trans (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans
    (H_sq_le _ _)

private theorem expceil_mono {i j : ℕ} (h : i ≤ j) :
    (⌈exp (Growth.rate * i)⌉₊ : ℝ) ≤ ⌈exp (Growth.rate * j)⌉₊ :=
  Nat.cast_le.mpr (Nat.ceil_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) Growth.pos.le)))

theorem H_mono (J : ℕ) {i j : ℕ} (hij : i ≤ j) : H J i ≤ H J j := by
  rw [H_eq, H_eq]
  exact add_le_add (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Nat.cast_le.mpr hij) _) _) (expceil_mono hij)

theorem H_shift_le (J j n : ℕ) : H (J+j) n ≤ H J (j+n) := by
  rw [H_eq, H_eq, Nat.cast_add, Nat.cast_add, add_assoc]
  simpa only [Nat.cast_add] using add_le_add_right (expceil_mono (Nat.le_add_left n j))
    (((J : ℝ) + (j + (n : ℝ)))^2)

private theorem expceil_next (j : ℕ) :
    (⌈exp (Growth.rate * ((j+1 : ℕ) : ℝ))⌉₊ : ℝ) ≤
      2 * (⌈exp (Growth.rate * j)⌉₊ : ℝ) := by
  have h : ⌈exp (Growth.rate * ((j+1 : ℕ) : ℝ))⌉₊ ≤ 2 * ⌈exp (Growth.rate * j)⌉₊ := by
    rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, exp_add, mul_comm]
    exact mul_le_mul Growth.step (Nat.le_ceil _) (exp_nonneg _) (by norm_num)
  exact_mod_cast h

theorem H_succ_le (hJ : 1 ≤ J) (j : ℕ) : H J (j+1) ≤ H J j * 4 := by
  have h : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hX : 1 ≤ (J : ℝ) + j := h.trans (le_add_of_nonneg_right (by positivity))
  rw [H_eq, H_eq, add_mul]
  refine add_le_add ?_ ?_
  · rw [Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg ((J : ℝ) + j - 1)]
  · have hc : (0 : ℝ) ≤ ⌈exp (Growth.rate * j)⌉₊ := by positivity
    exact (expceil_next j).trans (by linarith)

theorem H_next {j : ℕ} (hJ : 3 ≤ J) : H J (j+1) ≤ 2 * H J j := by
  have hX : 3 ≤ (J : ℝ) + j :=
    (show (3 : ℝ) ≤ J by exact_mod_cast hJ).trans (le_add_of_nonneg_right (by positivity))
  rw [H_eq, H_eq, mul_add]
  refine add_le_add ?_ (expceil_next j)
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith [sq_nonneg ((J : ℝ) + j - 3)]

theorem H_add_le (hJ : 1 ≤ J) (j n : ℕ) :
    H J (j+n) ≤ H J j * (1 + (n : ℝ))^2 * (exp Growth.rate)^n := by
  by_cases hn : n = 0
  · simp [hn]
  have h : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h' : (1 : ℝ) ≤ J + j := h.trans (le_add_of_nonneg_right (by positivity))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [H_eq, H_eq, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_exp Growth.pos.le)))
    rw [Nat.cast_add, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ n by positivity)]
  · have htwo : 2 ≤ (1 + (n : ℝ))^2 := by nlinarith
    calc
      _ ≤ 2 * exp (Growth.rate * ((j+n : ℕ) : ℝ)) := by
        have hx := one_le_exp (mul_nonneg Growth.pos.le (Nat.cast_nonneg (j+n)))
        linarith only [hx, Nat.ceil_lt_add_one (exp_nonneg (Growth.rate * ((j+n : ℕ) : ℝ)))]
      _ = exp (Growth.rate * j) * 2 * (exp Growth.rate)^n := by
        rw [Nat.cast_add, mul_add, exp_add, mul_comm Growth.rate (n : ℝ), exp_natCast_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.le_ceil _) htwo (by norm_num) (by positivity)) (by positivity)

theorem H_upper (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, H J j ≤ C * exp (Growth.rate * j) := by
  obtain ⟨B, hB⟩ := (summable_pow_mul_exp_neg_nat_mul 2 Growth.pos).tendsto_atTop_zero.bddAbove_range
  refine ⟨2 * (J : ℝ)^2 + 2 * |B| + 2, by positivity, ?_⟩
  intro j
  have hx : (j : ℝ)^2 * exp (-Growth.rate * j) ≤ |B| :=
    (hB (Set.mem_range_self j)).trans (le_abs_self _)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hx
  have he := one_le_exp (mul_nonneg Growth.pos.le (Nat.cast_nonneg j))
  rw [H_eq]
  nlinarith only [hx, he, Nat.ceil_lt_add_one (exp_nonneg (Growth.rate * j)),
    mul_le_mul_of_nonneg_left he (sq_nonneg (J : ℝ)), sq_nonneg ((J : ℝ) - j)]

end Kirchhoff.Cascade.Gaussian
