module

public import Kirchhoff.Gevrey.Statement
public import Kirchhoff.PDE.Sine
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Spectral estimates for the spatial Gevrey criterion

The frequency is positive and starts at one. The parameter b is the
s-th root of the base D in the derivative bound C D^k (k!)^s.
-/

noncomputable section
namespace Kirchhoff.SpatialGevrey

open Real Filter

def weight (s : ℝ) (n : ℕ) : ℝ := freq n ^ (1/s : ℝ)

def growth (s D : ℝ) (k : ℕ) : ℝ := D^k * (k.factorial : ℝ)^s

def Decay (s r : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, |a n| * exp (r * weight s n) ≤ C

variable {s r b D : ℝ}

theorem weight_pos (s : ℝ) (n : ℕ) : 0 < weight s n :=
  rpow_pos_of_pos (freq_pos n) _

theorem weight_pow (hs : 0 < s) (n : ℕ) : weight s n ^ s = freq n := by
  rw [weight, one_div, rpow_inv_rpow (freq_pos n).le hs.ne']

theorem growth_pos (s : ℝ) (hD : 0 < D) (k : ℕ) : 0 < growth s D k := by
  unfold growth
  positivity

theorem moment (hs : 0 < s) (hb : 0 < b) (n k : ℕ) :
    freq n ^ k ≤ growth s (b^s) k * exp (s/b * weight s n) := by
  let t := weight s n / b
  have ht : 0 < t := div_pos (weight_pos ..) hb
  have h₀ := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp t ht.le k)
  have h₁ : (weight s n) ^ k ≤ b^k * (exp t * (k.factorial:ℝ)) := by
    rw [show weight s n = b*t from (mul_div_cancel₀ _ hb.ne').symm, mul_pow]
    exact mul_le_mul_of_nonneg_left h₀ (pow_nonneg hb.le _)
  have h₂ := Real.rpow_le_rpow (by exact pow_nonneg (weight_pos s n).le _) h₁ hs.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (exp_pos _).le (by positivity), ← Real.exp_mul,
    ← Real.rpow_pow_comm (weight_pos s n).le, weight_pow hs, ← Real.rpow_pow_comm hb.le] at h₂
  refine h₂.trans_eq ?_
  rw [growth, show t*s = s/b * weight s n by unfold t; ring]
  ring

theorem exp_moments (hs : 0 < s) (hr : 0 < r) (k : ℕ) :
    Summable (fun n => freq n ^ k * exp (-(r * weight s n))) := by
  have hsum : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  let b := s/r
  have hb : 0 < b := div_pos hs hr
  refine Summable.of_nonneg_of_le (fun n => ?_) ?_
    (hsum.mul_left (growth s (b^s) (k+2)))
  · have := freq_pos n
    positivity
  intro n
  have hf := freq_pos n
  have hm := moment hs hb n (k+2)
  rw [show s/b = r by unfold b; field_simp, pow_add] at hm
  rw [mul_one_div, le_div_iff₀ (by positivity), exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _)]
  exact hm


variable {a : ℕ → ℝ} {q v : ℝ → ℝ}

/-- Extract a pointwise coefficient bound at the given radius. -/
theorem decay_of_data (h : GevreyData s r q v) :
    Decay s r (coeff q) ∧ Decay s r (coeff v) := by
  let W (n : ℕ) := exp (2*r*weight s n) *
    (freq n ^ 2 * coeff q n ^ 2 + coeff v n ^ 2)
  have hw : Summable W := h
  have hw₀ (n : ℕ) : 0 ≤ W n := by unfold W; positivity
  have hu (n : ℕ) (z : ℝ) (hz : z ^ 2 ≤ freq n ^ 2 * coeff q n ^ 2 + coeff v n ^ 2) :
      |z| * exp (r*weight s n) ≤ √(∑' i, W i) + 1 := by
    have ht : (|z| * exp (r*weight s n)) ^ 2 ≤ ∑' i, W i := by
      refine le_trans ?_ (hw.le_tsum n (fun j _ => hw₀ j))
      rw [mul_pow, sq_abs, sq (exp _), ← exp_add, mul_comm,
        show r * weight s n + r * weight s n = 2*r*weight s n by ring]
      exact mul_le_mul_of_nonneg_left hz (exp_pos _).le
    exact (le_sqrt_of_sq_le ht).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨⟨_, by positivity, fun n => hu n _ ?_⟩, ⟨_, by positivity, fun n => hu n _ ?_⟩⟩
  · have hn : 1 ≤ freq n := by unfold freq; simp
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_add_of_nonneg_left (by positivity)

/-- Any strict decrease of the radius pays for summation and the
two additional powers of the displacement frequency. -/
theorem Decay.square {R : ℝ} (h : Decay s R a) (hs : 0 < s) (hr : r < R) (k : ℕ) :
    Summable (fun n => exp (2*r*weight s n) * (freq n ^ k * a n ^ 2)) := by
  obtain ⟨C,hC,ha⟩ := h
  have hd := exp_moments hs (mul_pos (show (0:ℝ)<2 by norm_num) (sub_pos.mpr hr)) k
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hd.mul_right (C^2))
  · have := freq_pos n
    positivity
  have hn := freq_pos n
  have hv := pow_le_pow_left₀ (show 0 ≤ |a n| * exp (R*weight s n) by positivity) (ha n) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv
    (show 0 ≤ freq n ^ k * exp (-(2*(R-r)*weight s n)) by positivity))
  rw [mul_pow, sq_abs, sq (exp _), ← exp_add]
  have he : exp (2*r*weight s n) =
      exp (-(2*(R-r)*weight s n)) * exp (R*weight s n+R*weight s n) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact le_of_eq (by ring)

theorem data_of_decay {R : ℝ} (hs : 0 < s) (hr : r < R)
    (hq : Decay s R (coeff q)) (hv : Decay s R (coeff v)) : GevreyData s r q v := by
  have h := (hq.square hs hr 2).add (hv.square hs hr 0)
  simpa only [pow_zero, one_mul, ← mul_add, weight, GevreyData] using h

/-- The weighted absolute sum used for every derivative order. -/
theorem Decay.absolute {R : ℝ} (h : Decay s R a) (hs : 0 < s) (hr : r < R) :
    Summable (fun n => |a n| * exp (r * weight s n)) := by
  obtain ⟨C,hC,ha⟩ := h
  have hd := exp_moments hs (sub_pos.mpr hr) 0
  simp only [pow_zero, one_mul] at hd
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hd.mul_left C)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha n) (exp_pos _).le)
  rw [mul_assoc, ← exp_add, show R*weight s n + -((R-r)*weight s n) = r*weight s n by ring]

theorem Decay.moment_sum {R : ℝ} (h : Decay s R a) (hs : 0 < s) (hR : 0 < R)
    (k : ℕ) : Summable (fun n => freq n ^ k * |a n|) := by
  obtain ⟨C,hC,ha⟩ := h
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((exp_moments hs hR k).mul_right C)
  · have := freq_pos n
    positivity
  have hn := freq_pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha n)
    (show 0 ≤ freq n ^ k * exp (-(R*weight s n)) by positivity))
  rw [exp_neg]
  exact le_of_eq (by field_simp)

end Kirchhoff.SpatialGevrey
