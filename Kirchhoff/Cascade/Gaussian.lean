module

public import Kirchhoff.Cascade.ClockGrowth
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform estimates for the cascade with exponentially increasing waits

The large initial index `J` and the generation `j` are independent. The
quadratic summand of the wait makes the passive majorant smaller than any
fixed exponential in `J+j`. The additional exponential summand gives the
spectral gain. Its growth rate permits equality at both smallness tests.
-/

noncomputable section

namespace Kirchhoff.Cascade

open Real Filter
open scoped Topology

set_option linter.concreteInstances false

/-- The internal error scale. -/
def δ (κ : ℝ) (J j : ℕ) : ℝ := exp (-κ * ((J : ℝ) + j))

/-- The passive radius for either label of a given generation. -/
def R [Growth] (α : ℝ) (J l : ℕ) : ℝ := exp (-α * H J l / 4)

namespace Gaussian

variable {a α κ : ℝ} {J j : ℕ}

theorem delta_pos (κ : ℝ) (J j : ℕ) : 0 < δ κ J j := exp_pos _

theorem delta_small (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ, δ κ J j ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((summable_pow_mul_exp_neg_nat_mul 0 hκ).tendsto_atTop_zero.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop N] with J hJ j
  simpa only [Nat.cast_add, pow_zero, one_mul, δ] using hN (J+j) (hJ.trans (Nat.le_add_right _ _))

theorem summable_quadratic (ha : 1 < a) :
    Summable (fun n : ℕ => (1 + (n : ℝ))^2 * (a⁻¹)^n) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hr : ‖a⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ ha
  refine (((summable_pow_mul_geometric_of_norm_lt_one 0 hr).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2)).add
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr)).congr fun n => ?_
  simp only [pow_zero, pow_one]
  ring

variable [Growth]

theorem radius_pos (α : ℝ) (J l : ℕ) : 0 < R α J l := exp_pos _

theorem speed_ratio [Speed a] (ha : 1 < a) : 1 < a / exp Growth.rate := by
  apply (one_lt_div (exp_pos _)).mpr
  have hs : Growth.rate = log a / 3 := Speed.slope_eq
  exact (Real.exp_lt_exp.mpr (by linarith [Real.log_pos ha] : Growth.rate < log a)).trans_eq
    (Real.exp_log (zero_lt_one.trans ha))

/-- At equality in the exponent the extra part of the wait still gains
`exp (-κ * J)` uniformly, including the error from the ceiling. -/
theorem H_delta_small (hκ : 0 < κ) (hk : Growth.rate ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ, H J j * δ κ J j ≤ ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((summable_pow_mul_exp_neg_nat_mul 2 hκ).tendsto_atTop_zero.eventually_le_const he)
  filter_upwards [eventually_ge_atTop N, delta_small hκ he] with J hJ hd j
  have hquad : ((J : ℝ) + j)^2 * δ κ J j ≤ ε / 3 := by
    simpa only [Nat.cast_add, δ] using hN (J+j) (hJ.trans (Nat.le_add_right _ _))
  have hexp : exp (Growth.rate * j) * δ κ J j ≤ δ κ J 0 := by
    rw [δ, δ, ← exp_add, exp_le_exp, Nat.cast_zero]
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)]
  have hceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (exp_pos (Growth.rate * j)).le).le (delta_pos κ J j).le
  rw [add_mul, one_mul] at hceil
  simp only [H, waitBase, Nat.cast_add, Nat.cast_pow, add_mul]
  linarith only [hquad, hexp, hceil, hd j, hd 0]

/-- Total duration after generation `j`, with the common scale factor suppressed. -/
theorem duration_bound [Speed a] (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J → ∀ j : ℕ,
      Summable (fun n : ℕ => H J (j+n) / a^(j+n)) ∧
      (∑' n : ℕ, H J (j+n) / a^(j+n)) ≤ C * H J j * (a^j)⁻¹ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hs := summable_quadratic (speed_ratio ha)
  refine ⟨_, hs.tsum_pos (fun n => by positivity) 0 (by simp), ?_⟩
  intro J hJ j
  have hj := H_nonneg J j
  have hbound (n : ℕ) :
      H J (j+n) / a^(j+n) ≤
        (H J j * (a^j)⁻¹) * ((1 + (n : ℝ))^2 * ((a / exp Growth.rate)⁻¹)^n) := by
    calc
      _ ≤ H J j * (1 + (n : ℝ)) ^ 2 * (exp Growth.rate)^n / a^(j+n) :=
        div_le_div_of_nonneg_right (H_add_le hJ j n) (by positivity)
      _ = _ := by
        rw [div_eq_mul_inv, pow_add, mul_inv, inv_div, div_pow, div_eq_mul_inv]
        ring
  have hsum := hs.mul_left (H J j * (a^j)⁻¹)
  have hfin := Summable.of_nonneg_of_le (fun n => div_nonneg (H_nonneg J (j+n))
    (by positivity)) hbound hsum
  refine ⟨hfin, (hfin.tsum_le_tsum hbound hsum).trans_eq ?_⟩
  rw [tsum_mul_left]
  ring

/-! ## Weighted Gaussian estimates -/

theorem radius_sq (α : ℝ) (J l : ℕ) : R α J l ^ 2 = R (2*α) J l := by
  unfold R
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- On moving a later generation into the initial index, the exponential
portion of the wait can only decrease. -/
theorem radius_shift (hα : 0 < α) (J j n : ℕ) : R α J (j+n) ≤ R α (J+j) n := by
  rw [R, R, exp_le_exp, neg_mul, neg_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg
    (mul_le_mul_of_nonneg_left (H_shift_le J j n) hα.le)) (by norm_num)

omit [Growth] in
private theorem one_summable : Summable (fun n : ℕ => exp (-(n : ℝ))) := by
  simpa using (summable_pow_mul_exp_neg_nat_mul 0 (show (0 : ℝ) < 1 by norm_num))

theorem weighted_radius_bound (ha : 0 < a) (b : ℝ)
    (hb : b ≤ α * J / 4) (hl : log a + 1 ≤ α * J / 4) (hα : 0 < α) (l : ℕ) :
    a^l * R α J l ≤ exp (-b * J) * exp (-(l : ℝ)) := by
  have hp : a^l = exp ((l:ℝ) * log a) := by rw [Real.exp_natCast_mul, Real.exp_log ha]
  unfold R
  rw [hp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hjl : α * (J:ℝ) / 4 ≤ α * ((J:ℝ) + l) / 4 := by
    nlinarith [show (0:ℝ) ≤ l by positivity]
  nlinarith [mul_le_mul_of_nonneg_left (H_sq_le J l) hα.le,
    mul_le_mul_of_nonneg_right (hb.trans hjl) (show (0:ℝ) ≤ J by positivity),
    mul_le_mul_of_nonneg_right (hl.trans hjl) (show (0:ℝ) ≤ l by positivity)]

omit [Growth] in
private theorem radius_threshold (hα : 0 < α) (a b : ℝ) :
    ∀ᶠ J : ℕ in atTop, b ≤ α * J / 4 ∧ log a + 1 ≤ α * J / 4 := by
  have ht : Tendsto (fun J : ℕ => α * (J:ℝ) / 4) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_div_const (by norm_num)
  exact (ht.eventually (eventually_ge_atTop b)).and
    (ht.eventually (eventually_ge_atTop (log a + 1)))

theorem summable_weighted_R (hα : 0 < α) (ha : 0 < a) (J : ℕ) :
    Summable (fun l : ℕ => a^l * R α J l) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (radius_threshold hα a 0)
  obtain ⟨hb, hl⟩ := hN (J+N) (Nat.le_add_left N J)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (radius_pos _ _ _).le) ?_ (one_summable.mul_left (a^N))
  intro n
  have h := weighted_radius_bound ha 0 hb hl hα n
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  rw [Nat.add_comm n N, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (radius_shift hα J N n) (pow_nonneg ha.le n)).trans h)
    (by positivity)

theorem summable_weighted_R_sq (hα : 0 < α) (ha : 0 < a) (J : ℕ) :
    Summable (fun l : ℕ => a^l * R α J l ^ 2) := by
  simp_rw [radius_sq]
  exact summable_weighted_R (by positivity) ha J

theorem summable_tail (hα : 0 < α) (J j : ℕ) :
    Summable (fun n : ℕ => R α J (j+n) ^ 2) := by
  have hs : Summable (fun n : ℕ => R α (J+j) n ^ 2) := by
    simpa using summable_weighted_R_sq hα (show (0 : ℝ) < 1 by norm_num) (J+j)
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => pow_le_pow_left₀ (radius_pos _ _ _).le (radius_shift hα J j n) 2) hs

private def mass : ℝ := ∑' n : ℕ, exp (-(n : ℝ))

omit [Growth] in
private theorem mass_pos : 0 < mass :=
  one_summable.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

private theorem weighted_radius_total (hα : 0 < α) (ha : 0 < a) (b : ℝ) :
    ∀ᶠ J : ℕ in atTop, (∑' n : ℕ, a ^ n * R α J n) ≤ exp (-b * J) * mass := by
  filter_upwards [radius_threshold hα a b] with J hJ
  have h := (summable_weighted_R hα ha J).tsum_le_tsum
    (weighted_radius_bound ha b hJ.1 hJ.2 hα) (one_summable.mul_left (exp (-b * J)))
  rwa [tsum_mul_left] at h

/-- Weighted passive radii become small independently of the truncation. -/
theorem weighted_R_tendsto (hα : 0 < α) (ha : 0 < a) :
    Tendsto (fun J : ℕ => ∑' l : ℕ, a^l * R α J l) atTop (𝓝 0) := by
  have hu := one_summable.tendsto_atTop_zero.mul_const mass
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall ?_) ?_
  · intro J
    exact tsum_nonneg fun l => mul_nonneg (by positivity) (radius_pos _ _ _).le
  · simpa using weighted_radius_total hα ha 1

theorem weighted_R_sq_tendsto (hα : 0 < α) (ha : 0 < a) :
    Tendsto (fun J : ℕ => ∑' l : ℕ, a^l * R α J l ^ 2) atTop (𝓝 0) := by
  simp_rw [radius_sq]
  exact weighted_R_tendsto (by positivity) ha

omit [Growth] in
private theorem div_frequency_mul_exp (ha : 0 < a) (J j : ℕ) :
    (a^j)⁻¹ * exp (-log a * J) = exp (-log a * ((J:ℝ)+j)) := by
  have h : (a^j)⁻¹ = exp (-(j:ℝ) * log a) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log ha]
  rw [h, ← Real.exp_add]
  congr 1
  ring

/-- This estimate includes all low labels in the first positive sum. Thus the
same threshold works after restricting that sum to any `l < j` and truncating
the second sum. The initial-index gain is uniform
even at the threshold `Growth.rate + 2κ = log a`. -/
theorem freeze_small (hα : 0 < α) (ha : 1 < a) (_hκ : 0 < κ)
    (h : Growth.rate ≤ log a - 2 * κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ j : ℕ,
      H J j * (a^j)⁻¹ * (∑' l : ℕ, a^l * R α J l ^ 2) +
        (∑' n : ℕ, R α J (j+n) ^ 2) ≤ ε * (δ κ J j)^2 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hm := mass_pos
  have hα' : 0 < 2*α := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (weighted_radius_total hα' (show (0:ℝ)<1 by norm_num) (log a))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N,
    weighted_radius_total hα' ha0 (log a),
    H_delta_small (Growth.pos.trans_le h) h (show 0 < ε / (2 * mass) by positivity)]
    with J hJ hJn htot hsmall j
  have htail : (∑' n : ℕ, R α J (j+n)^2) ≤ exp (-log a * ((J:ℝ)+j)) * mass := by
    have hs : Summable (fun n : ℕ => R α (J+j) n ^ 2) := by
      simpa using summable_tail hα (J+j) 0
    refine ((summable_tail hα J j).tsum_le_tsum
      (fun n => pow_le_pow_left₀ (radius_pos _ _ _).le (radius_shift hα J j n) 2) hs).trans ?_
    simp_rw [radius_sq]
    simpa only [one_pow, one_mul, Nat.cast_add] using
      hN (J+j) (hJn.trans (Nat.le_add_right _ _))
  have hj := H_one_le hJ j
  have hH : 0 ≤ H J j := H_nonneg _ _
  have hfirst : H J j * (a^j)⁻¹ * (∑' l : ℕ, a^l * R α J l^2) ≤
      H J j * (exp (-log a * ((J:ℝ)+j)) * mass) := by
    simp_rw [radius_sq]
    apply (mul_le_mul_of_nonneg_left htot (show 0 ≤ H J j * (a^j)⁻¹ by positivity)).trans_eq
    rw [← div_frequency_mul_exp ha0]
    ring
  have hsec := htail.trans (le_mul_of_one_le_left (by positivity) hj)
  apply (add_le_add hfirst hsec).trans
  have hfactor : exp (-log a * ((J:ℝ)+j)) = δ (log a - 2 * κ) J j * (δ κ J j)^2 := by
    unfold δ
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hfactor]
  have hsmall' := (le_div_iff₀ (by positivity : 0 < 2 * mass)).mp (hsmall j)
  apply le_trans (b := (H J j * δ (log a - 2 * κ) J j * (2 * mass)) * (δ κ J j)^2)
  · exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right hsmall' (sq_nonneg _)

/-! ## Fixing the band width -/

/-- The high-frequency side, including the case of an empty past. -/
theorem past_bound (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J → ∀ l K : ℕ,
      (∑ j ∈ Finset.range (l-K), H J j * (a⁻¹)^(l-j)) ≤
        C * (a⁻¹)^K * H J l := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hq := inv_lt_one_of_one_lt₀ ha
  have hpos : 0 < a⁻¹ := by positivity
  have hs := summable_geometric_of_lt_one hpos.le hq
  refine ⟨_, hs.tsum_pos (fun _ => by positivity) 0 (by simp), ?_⟩
  intro J _ l K
  have hH := H_nonneg J l
  rw [← Finset.sum_range_reflect (fun j => H J j * (a⁻¹)^(l-j))]
  calc
    _ ≤ ∑ j ∈ Finset.range (l-K), (a⁻¹)^j * (a⁻¹)^K * H J l := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [← pow_add, mul_comm _ (H J l)]
      exact mul_le_mul (H_mono J (by omega))
        (pow_le_pow_of_le_one hpos.le hq.le (by omega)) (by positivity) hH
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)) hH

omit [Growth] in
/-- Fix the band using the original constants. Neither the periodic factors nor
the wait window occur in this estimate. -/
theorem choose_band {C : ℝ} (_hC : 0 < C) (hα : 0 < α) (ha : 1 < a) :
    ∀ᶠ K : ℕ in atTop, C * (1+(K:ℝ))^2 * (a⁻¹)^K ≤ α / 16 := by
  have ht := (summable_quadratic ha).tendsto_atTop_zero.const_mul C
  rw [mul_zero] at ht
  simpa only [mul_assoc] using ht.eventually_le_const (show 0 < α / 16 by positivity)

/-- The low-frequency side, uniformly over all finite terminal generations. -/
theorem future_bound [Speed a] (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 1 ≤ J → ∀ l K n : ℕ,
      (∑ j ∈ Finset.range n, H J (l+K+1+j) * (a⁻¹)^(K+1+j)) ≤
        C * (1+(K:ℝ))^2 * ((a / exp Growth.rate)⁻¹)^K * H J l := by
  obtain ⟨C, hC, hd⟩ := duration_bound ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  refine ⟨C, hC, ?_⟩
  intro J hJ l K n
  obtain ⟨hsum, hub⟩ := hd J hJ (l+K)
  let g (j : ℕ) := H J (l+K+j) / a^(l+K+j)
  have hnonneg (j : ℕ) : 0 ≤ g j := div_nonneg (H_nonneg _ _) (by positivity)
  have hshift : (∑ j ∈ Finset.range n, g (j+1)) ≤ ∑' j, g j := by
    apply le_trans _ (hsum.sum_le_tsum (Finset.range (n+1)) (fun j _ => hnonneg j))
    change _ ≤ ∑ j ∈ Finset.range (n+1), g j
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hnonneg 0)
  calc
    _ = a^l * ∑ j ∈ Finset.range n, g (j+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      rw [show l+K+(j+1) = l+(K+1+j) by omega,
        show l+K+1+j = l+(K+1+j) by omega, pow_add a l, inv_pow]
      field_simp
    _ ≤ a^l * (C * H J (l+K) * (a^(l+K))⁻¹) :=
      mul_le_mul_of_nonneg_left (hshift.trans hub) (by positivity)
    _ = C * (a⁻¹)^K * H J (l+K) := by
      rw [pow_add, inv_pow]
      field_simp
    _ ≤ C * (a⁻¹)^K * (H J l * (1+(K:ℝ))^2 * (exp Growth.rate)^K) :=
      mul_le_mul_of_nonneg_left (H_add_le hJ l K) (by positivity)
    _ = _ := by
      rw [inv_div, div_eq_mul_inv, mul_pow]
      ring

/-! ## Initial bound for short arcs -/

theorem summable_W (hα : 0 < α) (ha : 0 < a) (J : ℕ) :
    Summable (fun l : ℕ => (1 + a^(2*l)) * R α J l ^ 2) := by
  have h₁ := summable_weighted_R_sq hα (show (0:ℝ)<1 by norm_num) J
  have h₂ := summable_weighted_R_sq hα (show 0 < a^2 by positivity) J
  simp only [one_pow, one_mul] at h₁
  simpa only [pow_mul, add_mul, one_mul] using h₁.add h₂

theorem W_tendsto (hα : 0 < α) (ha : 0 < a) :
    Tendsto (fun J : ℕ => ∑' l : ℕ, (1 + a^(2*l)) * R α J l ^ 2) atTop (𝓝 0) := by
  have h₁ := weighted_R_sq_tendsto hα (show (0:ℝ)<1 by norm_num)
  have h₂ := weighted_R_sq_tendsto hα (show 0 < a^2 by positivity)
  have ht := h₁.add h₂
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards with J
  rw [← Summable.tsum_add (summable_weighted_R_sq hα (show (0:ℝ)<1 by norm_num) J)
    (summable_weighted_R_sq hα (show 0 < a^2 by positivity) J)]
  simp only [pow_mul, add_mul, one_mul, one_pow]

end Gaussian
end Kirchhoff.Cascade
