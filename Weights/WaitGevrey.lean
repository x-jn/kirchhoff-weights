module

public import Weights.WaitExamples
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# One finite weight for all Gevrey parameters

The estimates below apply to the spectral variable of the square root
of the operator. Both the continuous-spectrum and series versions use
one fixed moment of the given data.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory Real Asymptotics Examples
open scoped ENNReal

variable {s r : ℝ}

theorem logPower_two : IsWeight (logPower 2) ∧ FiniteWeight (logPower 2) :=
  ⟨logPower_weight 2, (finite_logPower_iff _).mpr (by norm_num)⟩

theorem eventual_gevrey_le_logPower (hs : 1 < s) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, 2 * r * x ^ (1/s) ≤ logPower 2 x := by
  let t := (1 - 1/s)/3
  have ht : 0 < t := div_pos (sub_pos.mpr
    ((div_lt_one (zero_lt_one.trans hs)).mpr hs)) (by norm_num)
  have hp := tendsto_rpow_atTop ht
  filter_upwards [eventually_ge_atTop (1:ℝ), hp.eventually (eventually_ge_atTop 2),
    hp.eventually (eventually_ge_atTop (8*r)), (isLittleO_log_rpow_atTop ht).bound
    (by norm_num : (0:ℝ) < 1)] with x hx h₂ h₈ hl
  have hx0 := zero_lt_one.trans_le hx
  have hl0 := Real.log_nonneg hx
  rw [Real.norm_of_nonneg hl0, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le t)] at hl
  have hlog : (2 + log x)^2 ≤ (2 * x^t)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hpow : x ^ ((1/s) + t + t + t) = x := by
    rw [show (1/s) + t + t + t = 1 by unfold t; ring, Real.rpow_one]
  rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0] at hpow
  simp only [logPower, sub_self, max_self, exp_zero, max_eq_right hx, Real.rpow_two]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * r * x ^ (1/s) * (2 * x ^ t)^2 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (8 * r) * (x ^ (1/s) * x ^ t * x ^ t) := by ring
    _ ≤ x ^ t * (x ^ (1/s) * x ^ t * x ^ t) :=
      mul_le_mul_of_nonneg_right h₈ (by positivity)
    _ = x := by rw [mul_comm, hpow]

/-- A uniform constant absorbs the entire compact interval below the threshold. -/
theorem gevrey_le_logPower (hs : 1 < s) (hr : 0 < r) :
    ∃ K : ℝ, ∀ x ≥ (1:ℝ), 2 * r * x ^ (1/s) ≤ logPower 2 x + K := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and (eventual_gevrey_le_logPower hs hr))
  have hA0 := zero_lt_one.trans_le (hA A le_rfl).1
  have hs0 := zero_lt_one.trans hs
  refine ⟨2 * r * A ^ (1/s), fun x hx => ?_⟩
  rcases le_total x A with h | h
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hx) h (by positivity : (0:ℝ) ≤ 1/s))
      (by positivity : 0 ≤ 2*r)).trans (le_add_of_nonneg_left (logPower_two.1.1 x hx))
  exact ((hA x h).2).trans (le_add_of_nonneg_right (by positivity))

theorem gevrey_exp_le_logPower (hs : 1 < s) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ (1:ℝ),
      exp (2 * r * x ^ (1/s)) ≤ K * (exp (logPower 2 x) * x) := by
  obtain ⟨C,h⟩ := gevrey_le_logPower hs hr
  refine ⟨exp C, (exp_pos _).le, fun x hx => ?_⟩
  apply (exp_le_exp.mpr (h x hx)).trans
  rw [exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (exp_pos _).le hx) (exp_pos _).le

/-- A weighted spectral moment, valid also for atomless data, controls
the squared norm of each exponential of the fractional power. -/
theorem gevrey_spectral_integral {ν : Measure ℝ}
    (hν : (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (logPower 2 x) * x) ∂ν) < ∞)
    (hs : 1 < s) (hr : 0 < r) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (2 * r * x ^ (1/s))) ∂ν) < ∞ := by
  obtain ⟨K,hK,h⟩ := gevrey_exp_le_logPower hs hr
  refine lt_of_le_of_lt ?_
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K)) hν)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  exact (ENNReal.ofReal_le_ofReal (h x hx)).trans_eq (ENNReal.ofReal_mul hK)

theorem gevrey_series {f g : ℝ → ℝ} (h : AllData (logPower 2) f g)
    (hs : 1 < s) (hr : 0 < r) :
    Summable (fun n => exp (2 * r * freq n ^ (1/s)) *
      (coeff f n ^ 2 + coeff g n ^ 2)) := by
  obtain ⟨K,_,hK⟩ := gevrey_exp_le_logPower hs hr
  have hw := h 1 1 one_pos one_pos
  simp only [one_mul, Real.rpow_one] at hw
  refine (hw.mul_left K).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hfreq : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK _ hfreq) (by positivity)

end Kirchhoff.Weights
