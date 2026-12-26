module

public import Kirchhoff.Gevrey.ScaleDecay
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Exponential estimates for central returns and switch endpoints

The lower bound on a half-stay at generation j controls the passive
radius at every label through j+1. The bounds with target tolerance at
k are uniform over a fixed number of intervening generations.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open Causal (Window)

variable {a : ℝ} {L : Shift} {r α μ ν ξ δ C : ℝ} {J j l k m K : ℕ} {w : ℕ → ℕ}

theorem eventually_scaled_rad (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (C : ℝ) (p : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ l : ℕ, C * rad a L r J l ≤ δ * eps J ^ p := by
  have hc : 0 < |C| + 1 := by positivity
  filter_upwards [eventually_point_small ha hL hg hr zero_lt_one p 0 (div_pos hδ hc)] with J h l
  have hu := h l
  rw [pow_zero, one_pow, one_mul, one_mul] at hu
  apply (mul_le_mul (le_trans (le_abs_self C) (le_add_of_nonneg_right zero_le_one))
    hu (rad_pos ..).le hc.le).trans_eq
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']

/-- Recent labels are negligible on the tolerance scale, even if the
comparison prefix extends a fixed distance beyond their generation. -/
theorem eventually_rad_tol (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ l k : ℕ, k ≤ l + K → rad a L r J l ≤ δ * tol a J k := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_point_small ha hL hg hr ha' 1 0
    (div_pos hδ (pow_pos ha' K))] with J h l k hlk
  have hu := h l
  rw [pow_zero, one_mul, pow_one] at hu
  have hv : rad a L r J l ≤ δ / a^K * tol a J l := by
    apply le_of_mul_le_mul_left _ (pow_pos ha' l)
    rw [mul_left_comm _ (δ / a^K), tol_cancel ha']
    exact hu
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left (tol_band ha J hlk)
    (by positivity : 0 ≤ δ / a^K)).trans_eq
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- A depth comparable with the wait makes every fixed exponential error
small on the local scale. The depth can also be measured from the other end. -/
theorem eventually_fade_tol (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hν : 0 < ν) (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (l k : ℕ), k ≤ l + K →
      ∀ d : ℝ, H a L J l ≤ 4 * d → exp (-ν*d) ≤ δ * tol a J k := by
  filter_upwards [eventually_rad_tol ha hL hg (show 0 < ν/4 by positivity) K hδ]
    with J h l k hk d hd
  apply le_trans _ (h l k hk)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hd hν.le]

theorem eventually_center (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hν : 0 < ν) (K : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {w : ℕ → ℕ}, Window K (base a L J) w →
      ∀ m d : ℕ, w m ≤ 4*d → exp (-ν*d) ≤ δ * tol a J (m/4) := by
  filter_upwards [eventually_fade_tol ha hL hg hν 0 hδ] with J h w hw m d hd
  exact h (m/4) (m/4) (by omega) d ((window_lower hw m).trans (by exact_mod_cast hd))

/-- The reference error with stronger exponent μ is negligible after
factoring out the prescribed exterior decay and any fixed power of ε. -/
theorem eventually_exterior (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hαμ : α < μ) (C : ℝ) (p : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (j : ℕ) (n : ℝ), H a L J j ≤ n →
      C * exp (-μ*n) ≤ δ * eps J ^ p * exp (-α*n) := by
  filter_upwards [eventually_scaled_rad ha hL hg (sub_pos.mpr hαμ) |C| p hδ] with J h j n hn
  have hu : exp (-(μ-α)*n) ≤ rad a L (μ-α) J j :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn
      (neg_nonpos.mpr (sub_nonneg.mpr hαμ.le)))
  rw [show -μ*n = -(μ-α)*n + -α*n by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (le_abs_self C) hu
    (Real.exp_pos _).le (abs_nonneg _)).trans (h j)) (Real.exp_pos _).le

theorem endpoint_clock (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hl : l ≤ j + 1) {n : ℝ} (hn : H a L J j ≤ n) :
    H a L J l ≤ 2 * a * n := by
  have ha' := zero_lt_one.trans ha
  exact ((H_mono ha hL hg J hl).trans (H_next ha hL hg hJ j)).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

theorem endpoint_seed (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hα : 0 < α) (hJ : 1 ≤ J) (hl : l ≤ j + 1) {n : ℝ} (hn : H a L J j ≤ n) :
    exp (-α*n) ≤ rad a L (α/(2*a)) J l := by
  have ha' := zero_lt_one.trans ha
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left (endpoint_clock ha hL hg hJ hl hn)
    (by positivity : 0 ≤ α / (2*a))).trans_eq
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- A fixed band constant and the exponential cost of all far transfers
still leave the prescribed passive radius. -/
theorem eventually_endpoint (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hα : 0 < α) (hmargin : r + ξ < α/(2*a)) (C : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ (j l : ℕ), l ≤ j + 1 → ∀ n : ℝ, H a L J j ≤ n →
      C * exp (ξ * H a L J l) * exp (-α*n) ≤ rad a L r J l := by
  have hq : 0 < α/(2*a) - ξ - r := by linarith only [hmargin]
  filter_upwards [eventually_ge_atTop 1, eventually_scaled_rad ha hL hg hq |C| 0 zero_lt_one]
    with J hJ h j l hl n hn
  have hu := h l
  rw [pow_zero, one_mul] at hu
  rw [mul_assoc]
  apply (mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left
    (endpoint_seed ha hL hg hα hJ hl hn) (Real.exp_pos _).le)
      (by positivity) (abs_nonneg _)).trans
  rw [rad_amplified]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hu (rad_pos a L r J l).le).trans_eq
    (one_mul _))
  rw [mul_assoc, rad_mul, sub_add_cancel]

/-- In comparing the old band projections one factor of H is harmless. -/
theorem eventually_endpoint_derivative (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (j l : ℕ), l ≤ j + 1 → ∀ n : ℝ, H a L J j ≤ n →
      H a L J l * exp (-α*n) ≤ δ := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_ge_atTop 1, eventually_H_rad ha hL hg
    (show 0 < α/(2*a) by positivity) 0 hδ] with J hJ h j l hl n hn
  have hu := h l
  rw [pow_zero, mul_one] at hu
  exact (mul_le_mul_of_nonneg_left (endpoint_seed ha hL hg hα hJ hl hn)
    (H_nonneg ..)).trans hu

#print axioms eventually_rad_tol
#print axioms eventually_center
#print axioms eventually_exterior
#print axioms eventually_endpoint
#print axioms eventually_endpoint_derivative

end Kirchhoff.Gevrey.Scale
