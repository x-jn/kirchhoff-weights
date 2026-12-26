module

public import Kirchhoff.Gevrey.ScaleTol

@[expose] public section

/-!
# Passive radii at the near-analytic clock

For any fixed weight Z, the weighted radii have a summable geometric
majorant. The factor left over after summing can be any power of the trial
width, even with a fixed polynomial loss in J. The shift and the decay
rate are fixed before taking this limit.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter Finset
open scoped Topology

variable {a : ℝ} {L : Shift} {r Z δ : ℝ} {J j k : ℕ}

theorem rad_pow (a : ℝ) (L : Shift) (r : ℝ) (J j m : ℕ) :
    rad a L r J j ^ m = rad a L (m*r) J j := by
  rw [rad, rad, ← Real.exp_natCast_mul]
  congr 1
  ring

theorem rad_mul (a : ℝ) (L : Shift) (r q : ℝ) (J j : ℕ) :
    rad a L r J j * rad a L q J j = rad a L (r+q) J j := by
  rw [rad, rad, rad, ← Real.exp_add]
  congr 1
  ring

theorem rad_amplified (a : ℝ) (L : Shift) (r q : ℝ) (J j : ℕ) :
    exp (q * H a L J j) * rad a L r J j = rad a L (r-q) J j := by
  rw [rad, rad, ← Real.exp_add]
  congr 1
  ring

theorem rad_antitone (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 ≤ r) (J : ℕ) : Antitone (rad a L r J) := by
  intro j k hjk
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (H_mono ha hL hg J hjk) (neg_nonpos.mpr hr))

theorem H_linear (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (J j : ℕ) :
    (J:ℝ)^2 * (1 + j * (ratio a L - 1)) ≤ H a L J j := by
  have h : 1 < ratio a L := hg
  exact (mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow
    (by linarith : -1 ≤ ratio a L) j) (sq_nonneg _)).trans (H_ratio_lower ha hL J j)

/-- Uniform geometric domination after paying an arbitrary power of
the trial width. -/
theorem eventually_point (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ, Z^j * rad a L r J j ≤ eps J ^ p * (1/2)^j := by
  have hq : 0 < ratio a L - 1 := sub_pos.mpr hg
  have h₁ : Tendsto (fun J : ℕ => r * J) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have h₂ : Tendsto (fun J : ℕ => r * (ratio a L - 1) * (J:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos hr hq)
  filter_upwards [h₁.eventually (eventually_ge_atTop (p:ℝ)),
    h₂.eventually (eventually_ge_atTop (log Z - log (1/2)))] with J hp hZ' j
  have hw : Z^j = exp ((j:ℝ) * log Z) := by rw [Real.exp_natCast_mul, Real.exp_log hZ]
  have hh : (1/2 : ℝ)^j = exp ((j:ℝ) * log (1/2)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 1/2)]
  rw [hw, hh, eps_pow, rad, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) J),
    mul_le_mul_of_nonneg_right hZ' (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left (H_linear ha hL hg J j) hr.le]

/-- Pointwise bound with a fixed polynomial loss on any prescribed
positive scale. -/
theorem eventually_point_small (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ,
      (J:ℝ)^n * (Z^j * rad a L r J j) ≤ δ * eps J ^ p := by
  filter_upwards [eventually_point ha hL hg hr hZ (p+1),
    (pow_eps_tendsto n).eventually_le_const hδ] with J h he j
  have hε := eps_pos J
  apply (mul_le_mul_of_nonneg_left (h j) (by positivity : 0 ≤ (J:ℝ)^n)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ eps J ^ p))
  rw [pow_succ]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (n := j) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
      (by positivity : 0 ≤ (J:ℝ)^n)).trans_eq
  ring

/-- The summability proof accompanies the bound on the infinite sum. -/
theorem eventually_weighted (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop,
      Summable (fun j : ℕ => Z^j * rad a L r J j) ∧
      (J:ℝ)^n * (∑' j : ℕ, Z^j * rad a L r J j) ≤ δ * eps J ^ p := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht : (∑' j : ℕ, (1/2 : ℝ)^j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  filter_upwards [eventually_point ha hL hg hr hZ (p+1),
    eventually_pow_eps n 2 hδ] with J h he
  have hε := eps_pos J
  have hm := hs.mul_left (eps J ^ (p+1))
  have hf := Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (rad_pos ..).le) h hm
  have hu := hf.tsum_le_tsum h hm
  rw [tsum_mul_left, ht, pow_succ] at hu
  refine ⟨hf, (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (J:ℝ)^n)).trans ?_⟩
  exact (le_of_eq (by ring : (J:ℝ)^n * (eps J ^ p * eps J * 2) =
    2 * ((J:ℝ)^n * eps J) * eps J ^ p)).trans
      (mul_le_mul_of_nonneg_right he (by positivity))

/-- All positive integer moments of the radius, with arbitrary exponential
frequency weight Z, are smaller than any prescribed power of ε. -/
theorem eventually_moment (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop,
      Summable (fun j : ℕ => Z^j * rad a L r J j ^ m) ∧
      (J:ℝ)^n * (∑' j : ℕ, Z^j * rad a L r J j ^ m) ≤ δ * eps J ^ p := by
  simp_rw [rad_pow]
  exact eventually_weighted ha hL hg (by positivity) hZ p n hδ

theorem eventually_finite_moment (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ S : Finset ℕ,
      (J:ℝ)^n * (∑ j ∈ S, Z^j * rad a L r J j ^ m) ≤ δ * eps J ^ p := by
  filter_upwards [eventually_moment ha hL hg hr hZ p n hm hδ] with J h S
  exact (mul_le_mul_of_nonneg_left (h.1.sum_le_tsum S (fun j _ =>
    mul_nonneg (by positivity) (pow_nonneg (rad_pos ..).le m))) (by positivity)).trans h.2

/-- Removing a fixed amount of exponential decay from a radius pays for a
linear loss in the wait length. -/
theorem H_rad_le (a : ℝ) (L : Shift) (hr : 0 < r) (J j : ℕ) :
    H a L J j * rad a L r J j ≤ (2/r) * rad a L (r/2) J j := by
  have hm : (r/2) * H a L J j ≤ exp ((r/2) * H a L J j) := by
    linarith only [Real.add_one_le_exp ((r/2) * H a L J j)]
  have hu := mul_le_mul_of_nonneg_right hm (rad_pos a L r J j).le
  rw [rad_amplified, sub_half] at hu
  apply (le_of_eq (by ring_nf; field_simp :
    H a L J j * rad a L r J j =
    (2/r) * ((r/2) * H a L J j * rad a L r J j))).trans
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- In particular, the band derivative loss H is negligible. -/
theorem eventually_H_rad (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (p : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ, H a L J j * rad a L r J j ≤ δ * eps J ^ p := by
  filter_upwards [eventually_point_small ha hL hg (half_pos hr) zero_lt_one p 0
    (show 0 < r / 2 * δ by positivity)] with J h j
  have h' := h j
  rw [pow_zero, one_mul, one_pow, one_mul] at h'
  apply (H_rad_le a L hr J j).trans
  apply (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 2/r)).trans_eq
  field_simp

#print axioms eventually_moment
#print axioms eventually_H_rad

end Kirchhoff.Gevrey.Scale
