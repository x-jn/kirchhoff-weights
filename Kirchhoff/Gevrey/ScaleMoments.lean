module

public import Kirchhoff.Gevrey.ScaleDecay
public import Kirchhoff.Cascade.ShortArcs
public import Kirchhoff.Cascade.Trial
public import Kirchhoff.Analysis.GaussianMajorant

@[expose] public section

/-!
# Uniform passive moment bounds for the two-letter cascade

The threshold for J precedes the truncation, the passive set, the
generation in the tail bound and the choice of any particular arc.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter Finset
open Cascade (Label)
open Cascade.Trial (Mode)
open Terminal.GaussianMajorant (summable_labels tsum_labels)

variable {a : ℝ} {L : Shift} {r Z δ : ℝ}

theorem eventually_labels (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop,
      Summable (fun i : Label => Z^i.1 * rad a L r J i.1 ^ m) ∧
      (J:ℝ)^n * (∑' i : Label, Z^i.1 * rad a L r J i.1 ^ m) ≤ δ * eps J ^ p := by
  filter_upwards [eventually_moment ha hL hg hr hZ p n hm (half_pos hδ)] with J h
  have hp (l : ℕ) : 0 ≤ Z^l * rad a L r J l ^ m :=
    mul_nonneg (by positivity) (pow_nonneg (rad_pos ..).le m)
  refine ⟨summable_labels h.1 hp, ?_⟩
  rw [tsum_labels h.1 hp]
  linarith only [h.2]

theorem eventually_modes (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) (p n : ℕ) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (S : Finset (Mode N)),
      (J:ℝ)^n * (∑ i ∈ S, Z^i.val.1 * rad a L r J i.val.1 ^ m) ≤ δ * eps J ^ p := by
  filter_upwards [eventually_moment ha hL hg hr hZ p n hm (half_pos hδ)] with J h N S
  have hu := Cascade.ShortArcs.sum_all_labels h.1
    (fun l => mul_nonneg (by positivity) (pow_nonneg (rad_pos ..).le m)) S
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (J:ℝ)^n)).trans
  linarith only [h.2]

theorem eventually_squares (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (S : Finset (Mode N)),
      (∑ i ∈ S, rad a L r J i.val.1 ^ 2) ≤ δ * eps J ^ 2 := by
  simpa only [one_pow, pow_zero, one_mul] using
    eventually_modes ha hL hg hr zero_lt_one 2 0 (by decide : 0 < 2) hδ

/-- The passive energy with the second frequency moment, used on each short arc. -/
theorem eventually_weighted_input (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (U : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)) (ρ : Mode N → ℝ),
      (∀ i ∈ P, |ρ i| ≤ U * a ^ i.val.1) →
      (∑ i ∈ P, (1 + ρ i ^ 2) * rad a L r J i.val.1 ^ 2) ≤ δ * eps J ^ 2 := by
  have ha' := zero_lt_one.trans ha
  have hU : 0 < 1 + U^2 := by positivity
  filter_upwards [eventually_modes ha hL hg hr (pow_pos ha' 2) 2 0 (by decide : 0 < 2)
    (div_pos hδ hU)] with J h N P ρ hρ
  have hm := h P
  rw [pow_zero, one_mul] at hm
  apply le_trans _ ((mul_le_mul_of_nonneg_left hm hU.le).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ hU.ne']))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hρ i hi) 2
  rw [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hs
  linarith only [hs, one_le_pow₀ (n := i.val.1) (one_le_pow₀ (n := 2) ha.le)]

/-- The high part is small even on the decreasing, generation-dependent scale.
An arbitrary exponential weight and any positive integer moment are allowed. -/
theorem eventually_tail (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hZ : 0 < Z) {m : ℕ} (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)) (k : ℕ),
      (∀ i ∈ P, k ≤ i.val.1) →
      (∑ i ∈ P, Z^i.val.1 * rad a L r J i.val.1 ^ m) ≤ δ * tol a J k := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_modes ha hL hg hr (mul_pos ha' hZ) 1 0 hm hδ] with J h N P k hk
  have hm' := h P
  rw [pow_zero, one_mul, pow_one] at hm'
  apply le_of_mul_le_mul_left _ (pow_pos ha' k)
  rw [mul_left_comm _ δ, tol_cancel ha', Finset.mul_sum]
  apply le_trans _ hm'
  refine sum_le_sum fun i hi => ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le (hk i hi))
    (mul_nonneg (by positivity) (pow_nonneg (rad_pos ..).le _))

theorem eventually_high (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)) (k : ℕ),
      (∀ i ∈ P, k ≤ i.val.1) →
      (∑ i ∈ P, rad a L r J i.val.1 ^ 2) ≤ δ * tol a J k := by
  simpa only [one_pow, one_mul] using
    eventually_tail ha hL hg hr zero_lt_one (by decide : 0 < 2) hδ

/-- The slow passive increments on any subset are small on the same scale. -/
theorem eventually_slow (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)) (k : ℕ),
      (∑ i ∈ P, (a ^ i.val.1 / a ^ k) * rad a L r J i.val.1 ^ 2) ≤ δ * tol a J k := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_modes ha hL hg hr ha' 1 0 (by decide : 0 < 2) hδ] with J h N P k
  have hm := h P
  rw [pow_zero, one_mul, pow_one] at hm
  rw [tol, ← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (a^k)⁻¹))
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => le_of_eq (by rw [div_eq_mul_inv]; ring)

/-- In the difference estimate an exponential loss on a passive difference is
absorbed by the remaining radius. -/
theorem eventually_amplified (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    {q : ℝ} (hq : q < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)),
      (∑ i ∈ P, exp (q * H a L J i.val.1) * rad a L r J i.val.1) ≤ δ := by
  simp_rw [rad_amplified]
  simpa only [one_pow, pow_zero, one_mul, pow_one, mul_one] using
    eventually_modes ha hL hg (sub_pos.mpr hq) zero_lt_one 0 0 (by decide : 0 < 1) hδ

#print axioms eventually_labels
#print axioms eventually_weighted_input
#print axioms eventually_high
#print axioms eventually_slow
#print axioms eventually_amplified

end Kirchhoff.Gevrey.Scale
