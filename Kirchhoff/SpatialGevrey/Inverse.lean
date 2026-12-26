module

public import Kirchhoff.SpatialGevrey.SineBounds

@[expose] public section

/-!
# From compatible endpoint jets to exponential decay

Repeated integration by parts is used in pairs. Rounding the derivative
order down to an even integer loses a fixed multiplicative constant.
-/

noncomputable section
namespace Kirchhoff.SpatialGevrey

open MeasureTheory Real Set Filter
open scoped ContDiff

variable {f g : ℝ → ℝ} {s b D : ℝ}

/-- The sine coefficients of two representatives of the same function agree. -/
theorem coeff_ae (h : f =ᵐ[stringMeasure] g) : coeff f = coeff g := by
  funext n
  exact integral_congr_ae (h.mul (Filter.EventuallyEq.refl _ (sine n)))

/-- Spatial regularity with derivatives taken inside the closed interval.
Only these one-sided derivatives are prescribed at the boundary. -/
structure OnSegment (s D : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc 0 π)
  even : ∀ k : ℕ, iteratedDerivWithin (2*k) f (Icc 0 π) 0 = 0 ∧
    iteratedDerivWithin (2*k) f (Icc 0 π) π = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x ∈ Icc 0 π,
    |iteratedDerivWithin k f (Icc 0 π) x| ≤ C * growth s D k

theorem Extension.onSegment (h : Extension f g) (hb : Bounds s D univ g) :
    OnSegment s D g := by
  have he (k : ℕ) (x : ℝ) (hx : x ∈ Icc 0 π) :
      iteratedDerivWithin k g (Icc 0 π) x = iteratedDeriv k g x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc pi_pos)
      ((contDiff_infty.mp h.smooth k).contDiffAt) hx
  refine ⟨h.smooth.contDiffOn, fun k => ?_, ?_⟩
  · rw [he _ _ (left_mem_Icc.mpr pi_pos.le), he _ _ (right_mem_Icc.mpr pi_pos.le)]
    exact h.compatible k
  · obtain ⟨C,hC,hb⟩ := hb
    refine ⟨C,hC,fun k x hx => ?_⟩
    rw [he k x hx]
    exact hb k x (mem_univ _)

theorem OnSegment.smoothWithin (h : OnSegment s D f) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin k f (Icc 0 π)) (Icc 0 π) := by
  induction k with
  | zero => simpa using h.smooth
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc pi_pos)).mp ih).2

/-- Every pair of integrations by parts contributes the square of the frequency. -/
theorem OnSegment.parts (h : OnSegment s D f) (n k : ℕ) :
    |coeff (iteratedDerivWithin (2*k) f (Icc 0 π)) n| = freq n ^ (2*k) * |coeff f n| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hreg := h.smoothWithin (2*k)
    have hl := coeff_laplacian (hreg.of_le (by norm_cast : (2:ℕ∞ω) ≤ ∞))
      (h.even k).1 (h.even k).2 n
    have hh : coeff (laplacian (iteratedDerivWithin (2*k) f (Icc 0 π))) n =
        -coeff (iteratedDerivWithin (2*k+2) f (Icc 0 π)) n := by
      unfold coeff
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [laplacian_eq_neg_derivWithin hx, neg_mul, iteratedDerivWithin_succ,
        iteratedDerivWithin_succ]
    rw [hh] at hl
    have he := congrArg abs hl
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (freq n)), ih] at he
    rw [Nat.mul_succ, he, pow_add]
    ring

theorem integral_bound (n : ℕ) {M : ℝ} (h : ∀ x ∈ Icc 0 π, |f x| ≤ M) :
    |coeff f n| ≤ M * √(2/π) * π := by
  have hv : volume (Ioo 0 π) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have he := norm_setIntegral_le_of_norm_le_const
    (f := fun x => f x * sine n x) (C := M * √(2/π)) hv (by
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h x (Ioo_subset_Icc_self hx)) (abs_sine_le n x)
        (abs_nonneg _) ((abs_nonneg _).trans (h x (Ioo_subset_Icc_self hx))))
  simpa only [Real.norm_eq_abs, Real.volume_real_Ioo, sub_zero, max_eq_left pi_pos.le, coeff] using he

/-- Choose an even derivative order with a two-unit rounding loss. -/
theorem choose_even (hs : 1 ≤ s) (hb : 0 < b) (n : ℕ) :
    ∃ k : ℕ, growth s (b^s) (2*k) ≤ (freq n / 2) ^ (2*k) ∧
      exp (log 2 / (2*b) * weight s n) ≤ 4 * (2:ℝ) ^ (2*k) := by
  let y := weight s n / (4*b)
  let k := ⌊y⌋₊
  have hy : 0 < y := div_pos (weight_pos ..) (by positivity)
  have hk : (k : ℝ) ≤ y := Nat.floor_le hy.le
  have hk' : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have h₀ := freq_pos n
  have hs' := zero_lt_one.trans_le hs
  refine ⟨k, ?_, ?_⟩
  · have hm : b * ((2*k : ℕ) : ℝ) * 2 ≤ weight s n := by
      push_cast
      have ht := (le_div_iff₀ (by positivity : 0 < 4*b)).mp hk
      linarith only [ht]
    have hx : b^s * (((2*k:ℕ) : ℝ)^s) ≤ freq n / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le
        (by norm_num : (1:ℝ) ≤ 2) hs) (by positivity : 0 ≤ b^s * (((2*k:ℕ):ℝ)^s))).trans ?_
      rw [← Real.mul_rpow hb.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      exact (Real.rpow_le_rpow (by positivity) hm hs'.le).trans_eq (weight_pow hs' n)
    have hi : ((2*k).factorial : ℝ) ≤ ((2*k:ℕ) : ℝ) ^ (2*k) := by
      exact_mod_cast Nat.factorial_le_pow (2*k)
    unfold growth
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi hs'.le)
      (by positivity : 0 ≤ (b ^ s) ^ (2*k))).trans ?_
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hx _
  · have hp : 0 < log 2 := Real.log_pos (by norm_num)
    have he : log 2 / (2*b) * weight s n ≤ ((2*k+2 : ℕ) : ℝ) * log 2 := by
      rw [show log 2 / (2*b) * weight s n = (2*y)*log 2 by unfold y; ring]
      apply mul_le_mul_of_nonneg_right _ hp.le
      push_cast
      linarith only [hk']
    refine (exp_le_exp.mpr he).trans_eq ?_
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2), pow_add]
    ring

theorem OnSegment.decay (H : OnSegment s (b^s) f) (hs : 1 ≤ s) (hb : 0 < b) :
    Decay s (log 2 / (2*b)) (coeff f) := by
  obtain ⟨C,hC,h⟩ := H.bounds
  refine ⟨4 * (C * √(2/π) * π), by positivity, fun n => ?_⟩
  obtain ⟨k,hk,hk'⟩ := choose_even hs hb n
  have ht := integral_bound n (h (2*k))
  rw [H.parts] at ht
  have hn := freq_pos n
  have hu : freq n ^ (2*k) * |coeff f n| ≤
      C * (freq n / 2) ^ (2*k) * √(2/π) * π := by
    refine ht.trans ?_
    gcongr
  rw [div_pow] at hu
  refine (mul_le_mul_of_nonneg_left hk' (abs_nonneg _)).trans ?_
  field_simp at hu
  linarith only [hu]

end Kirchhoff.SpatialGevrey
