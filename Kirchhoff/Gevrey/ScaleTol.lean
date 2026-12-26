module

public import Kirchhoff.Gevrey.Scale

@[expose] public section

/-!
# The per-return tolerance and cumulative errors

The estimates apply to every finite set of generations, at any truncation.
An earlier generation may use the smaller tolerance at the end of a common
prefix of two solutions. All smallness thresholds precede the choice of
the counts in the waiting windows.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter Finset
open FarSum (profile profile_weight)
open scoped Topology

variable {a : ℝ} {L : Shift} {δ : ℝ} {J j k : ℕ}

theorem eps_pow (J p : ℕ) : eps J ^ p = exp (-(p:ℝ) * J) := by
  rw [eps, ← Real.exp_natCast_mul, mul_neg, neg_mul]

theorem pow_eps_tendsto (n : ℕ) :
    Tendsto (fun J : ℕ => (J:ℝ)^n * eps J) atTop (𝓝 0) := by
  simpa only [eps, neg_mul, one_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul n (show (0 : ℝ) < 1 by norm_num)).tendsto_atTop_zero

theorem eventually_pow_eps (n : ℕ) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, C * ((J:ℝ)^n * eps J) ≤ δ := by
  simpa only [mul_zero] using ((pow_eps_tendsto n).const_mul C).eventually_le_const
    (show C * 0 < δ by simpa only [mul_zero] using hδ)

theorem eventually_eps (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, C * eps J ≤ δ := by
  simpa only [pow_zero, one_mul] using eventually_pow_eps 0 C hδ

theorem tol_cancel (ha : 0 < a) (J j : ℕ) : a^j * tol a J j = eps J := by
  rw [tol, mul_left_comm, mul_inv_cancel₀ (by positivity : a^j ≠ 0), mul_one]

theorem tol_antitone (ha : 1 < a) (J : ℕ) : Antitone (tol a J) := by
  have ha' := zero_lt_one.trans ha
  intro i j hij
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ ha.le hij))
    (eps_pos J).le

theorem tol_shift (ha : 0 < a) (J j k : ℕ) : tol a J j = a^k * tol a J (j+k) := by
  rw [tol, tol, pow_add]
  field_simp

theorem tol_band (ha : 1 < a) (J : ℕ) {l : ℕ} (hk : k ≤ l+j) :
    tol a J l ≤ a^j * tol a J k := by
  have ha' := zero_lt_one.trans ha
  rw [tol_shift ha' J l j]
  exact mul_le_mul_of_nonneg_left (tol_antitone ha J hk) (by positivity)

theorem sum_tol (ha : 1 < a) (J : ℕ) (s : Finset ℕ) :
    (∑ j ∈ s, tol a J j) ≤ eps J * FarSum.geometric a := by
  have h := FarSum.shifted_geometric_sum (l := 0) (K := 0) (s := s) ha
    (fun _ _ => Nat.zero_le _)
  simp only [Nat.sub_zero, pow_zero, mul_one] at h
  rw [show (∑ j ∈ s, tol a J j) = eps J * (∑ j ∈ s, (a⁻¹)^j) by
    simp only [tol, Finset.mul_sum, inv_pow]]
  exact mul_le_mul_of_nonneg_left h (eps_pos J).le

theorem H_tol_weight (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (j : ℕ) :
    H a L J j * tol a J j ≤ 2 * ((J:ℝ)^2 * eps J) * profile L j := by
  have ha' := zero_lt_one.trans ha
  apply (mul_le_mul_of_nonneg_right ((clock ha hL hg hJ).upper j)
    (tol_pos ha' J j).le).trans_eq
  rw [tol]
  field_simp

theorem H_tol_bound (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hjk : j ≤ k) :
    H a L J j * tol a J k ≤ 2 * ((J:ℝ)^2 * eps J) := by
  have he := eps_pos J
  exact (mul_le_mul_of_nonneg_left (tol_antitone ha J hjk) (H_nonneg ..)).trans
    ((H_tol_weight ha hL hg hJ j).trans
      (mul_le_of_le_one_right (by positivity) ((profile_weight ha hL).le_one j)))

theorem sum_H_tol (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (s : Finset ℕ) :
    (∑ j ∈ s, H a L J j * tol a J j) ≤ 2 * ((J:ℝ)^2 * eps J) * (FarSum.total L) := by
  have he := eps_pos J
  apply (sum_le_sum (s := s) (fun j _ => H_tol_weight ha hL hg hJ j)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((profile_weight ha hL).sums_weight s) (by positivity)

theorem eventually_H_tol (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ j k : ℕ, j ≤ k → C * H a L J j * tol a J k ≤ δ := by
  filter_upwards [eventually_ge_atTop 1, eventually_pow_eps 2 (|C| * 2) hδ] with J hJ h j k hjk
  rw [mul_assoc]
  apply le_trans _ h
  rw [mul_assoc |C|]
  exact mul_le_mul (le_abs_self C) (H_tol_bound ha hL hg hJ hjk)
    (mul_nonneg (H_nonneg ..) (tol_pos (zero_lt_one.trans ha) ..).le) (abs_nonneg _)

theorem eventually_sum_H_tol (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ s : Finset ℕ, C * (∑ j ∈ s, H a L J j * tol a J j) ≤ δ := by
  filter_upwards [eventually_ge_atTop 1, eventually_pow_eps 2 (|C| * 2*(FarSum.total L)) hδ] with J hJ h s
  apply le_trans _ h
  apply (mul_le_mul (le_abs_self C) (sum_H_tol ha hL hg hJ s)
    (sum_nonneg (fun _ _ => mul_nonneg (H_nonneg ..)
      (tol_pos (zero_lt_one.trans ha) ..).le)) (abs_nonneg _)).trans_eq
  ring

/-- Cost in generation units of all visits of one relative frequency.
The same estimate applies to a subset of the path. -/
theorem sum_relative (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (s : Finset ℕ) (l : ℕ) :
    (∑ j ∈ s, H a L J j * (a^l / a^j)) ≤ 2 * (J:ℝ)^2 * (FarSum.total L) * a^l := by
  have ha' := zero_lt_one.trans ha
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((clock ha hL hg hJ).duration (profile_weight ha hL) s) (by positivity : 0 ≤ a^l))
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => le_of_eq (by rw [inv_pow, div_eq_mul_inv]; ring)

/-- Summing an arbitrary error bounded by the tolerance times the number
of visits per generation still leaves an arbitrarily small total. -/
theorem eventually_sum_errors (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (s : Finset ℕ) (E : ℕ → ℝ),
      (∀ j ∈ s, E j ≤ C * H a L J j * tol a J j) → (∑ j ∈ s, E j) ≤ δ := by
  filter_upwards [eventually_sum_H_tol ha hL hg C hδ] with J h s E hE
  refine (sum_le_sum hE).trans ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact h s

end Kirchhoff.Gevrey.Scale
