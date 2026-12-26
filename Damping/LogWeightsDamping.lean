module

public import Damping.LogWeightsBasic

@[expose] public section

/-!
# The logarithmic correction to the square-root damping law

The modification at low frequencies is constructed for every real exponent.
The tail-integrability result also covers any nonnegative monotone modification.
-/

noncomputable section

open Set Real Filter MeasureTheory

namespace Damping.LogWeights

/-- The expression in the logarithmic example in Section 1. -/
def profile (p x : ℝ) : ℝ := x ^ (1 / 2 : ℝ) * (1 + log x) ^ (-p)

/-- Beyond this cutoff both power–log factors needed for monotonicity
have nonnegative derivatives. -/
def cutoff (p : ℝ) : ℝ := exp (4 * |p|)

/-- Extend the tail by a constant on the left. -/
def damping (p x : ℝ) : ℝ := profile p (max (cutoff p) x)

theorem one_le_cutoff (p : ℝ) : 1 ≤ cutoff p :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem profile_pos {x : ℝ} (p : ℝ) (hx : 1 ≤ x) : 0 < profile p x := by
  have h0 := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  unfold profile
  positivity

theorem damping_pos (p x : ℝ) : 0 < damping p x :=
  profile_pos p ((one_le_cutoff p).trans (le_max_left _ _))

theorem damping_eventuallyEq (p : ℝ) : damping p =ᶠ[atTop] profile p := by
  filter_upwards [eventually_ge_atTop (cutoff p)] with x hx
  exact congrArg (profile p) (max_eq_right hx)

private theorem log_ge_cutoff {p x : ℝ} (hx : cutoff p ≤ x) : 4 * |p| ≤ log x :=
  (Real.le_log_iff_exp_le (zero_lt_one.trans_le ((one_le_cutoff p).trans hx))).mpr hx

private theorem log_pos_cutoff {p x : ℝ} (hx : cutoff p ≤ x) : 0 < 1 + log x :=
  add_pos_of_pos_of_nonneg one_pos (log_nonneg ((one_le_cutoff p).trans hx))

theorem damping_monotone (p : ℝ) : Monotone (damping p) := by
  have hm : MonotoneOn (profile p) (Ici (cutoff p)) := by
    apply log_power_mono (zero_lt_one.trans_le (one_le_cutoff p))
      (fun _ hx => log_pos_cutoff hx)
    intro x hx
    linarith [log_ge_cutoff hx, le_abs_self p, abs_nonneg p]
  intro x y hxy
  exact hm (mem_Ici.mpr (le_max_left (cutoff p) x)) (mem_Ici.mpr (le_max_left (cutoff p) y))
    (max_le_max le_rfl hxy)

private theorem ratio_profile (p : ℝ) :
    MonotoneOn (fun x => x ^ (3 / 4 : ℝ) / profile p x) (Ici (cutoff p)) := by
  have hm := log_power_mono (a := 1/4) (c := p)
    (zero_lt_one.trans_le (one_le_cutoff p)) (b := 1)
    (fun _ hx => log_pos_cutoff hx)
    (fun _ hx => by linarith [log_ge_cutoff hx, neg_le_abs p])
  have heq : ∀ x ≥ cutoff p, x ^ (3 / 4 : ℝ) / profile p x =
      x ^ (1 / 4 : ℝ) * (1 + log x) ^ p := by
    intro x hx
    have hx0 := zero_lt_one.trans_le ((one_le_cutoff p).trans hx)
    have hl := log_pos_cutoff hx
    rw [profile, rpow_neg hl.le, ← div_div, div_inv_eq_mul, ← rpow_sub hx0]
    norm_num
  intro x hx y hy hxy
  dsimp only
  rw [heq x hx, heq y hy]
  exact hm hx hy hxy

/-- The exponent `θ = 3/4` works for every real `p` after the explicit
low-frequency modification. -/
theorem damping_ratio_mono (p : ℝ) :
    MonotoneOn (fun x => x ^ (3 / 4 : ℝ) / (1 + damping p x)) (Ici 1) := by
  have hm : MonotoneOn (fun x => x ^ (3 / 4 : ℝ) / damping p x) (Ici 1) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hpow := Real.rpow_le_rpow hx0 hxy (show (0 : ℝ) ≤ 3/4 by norm_num)
    dsimp only [damping]
    rcases le_total y (cutoff p) with hyc | hcy
    · rw [max_eq_left hyc, max_eq_left (hxy.trans hyc)]
      exact div_le_div_of_nonneg_right hpow (profile_pos p (one_le_cutoff p)).le
    rw [max_eq_right hcy]
    exact le_trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hx0 (le_max_right (cutoff p) x) (by norm_num))
      (damping_pos p x).le)
      (ratio_profile p (mem_Ici.mpr (le_max_left (cutoff p) x)) (mem_Ici.mpr hcy) (max_le hcy hxy))
  intro x hx y hy hxy
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hx) hxy (show (0 : ℝ) ≤ 3/4 by norm_num)
  have hd := (div_le_div_iff₀ (damping_pos p x) (damping_pos p y)).mp (hm hx hy hxy)
  apply (div_le_div_iff₀ (add_pos one_pos (damping_pos p x))
    (add_pos one_pos (damping_pos p y))).mpr
  rw [mul_add, mul_add, mul_one, mul_one]
  exact add_le_add hpow hd

private theorem profile_sq_div {x : ℝ} (p : ℝ) (hx : 1 ≤ x) :
    (profile p x)^2 / x^2 = x⁻¹ * (1 + log x) ^ (-2 * p) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 < 1 + log x := add_pos_of_pos_of_nonneg one_pos (log_nonneg hx)
  rw [profile, mul_pow, sq (x ^ (1 / 2 : ℝ)), sq ((1 + log x) ^ (-p)),
    ← rpow_add hx0, ← rpow_add hl, show 1 / 2 + 1 / 2 = (1 : ℝ) by norm_num, Real.rpow_one,
    show -p + -p = -2 * p by ring]
  field_simp

private theorem integrableOn_sq_div_compact {γ : ℝ → ℝ} (hm : MonotoneOn γ (Ici 1))
    (hn : ∀ x ≥ 1, 0 ≤ γ x) (R : ℝ) :
    IntegrableOn (fun x => γ x ^ 2 / x ^ 2) (Ioc 1 R) := by
  have hm2 : MonotoneOn (fun x => γ x ^ 2) (Icc 1 R) := by
    intro x hx y hy hxy
    exact pow_le_pow_left₀ (hn x hx.1) (hm hx.1 hy.1 hxy) _
  have hi : IntegrableOn (fun x => γ x ^ 2) (Ioc 1 R) :=
    (hm2.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  apply hi.mono' (hi.aestronglyMeasurable.aemeasurable.div
    (measurable_id.pow_const (2 : ℕ)).aemeasurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change ‖γ x ^ 2 / x ^ 2‖ ≤ γ x ^ 2
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hx.1.le (n := 2))

/-- The square term has the same threshold for every admissible choice
of the damping at bounded frequencies. Equality gives divergence. -/
theorem log_damping_square_iff {p : ℝ} {γ : ℝ → ℝ} (hm : MonotoneOn γ (Ici 1))
    (hn : ∀ x ≥ 1, 0 ≤ γ x) (he : γ =ᶠ[atTop] profile p) :
    IntegrableOn (fun x => γ x ^ 2 / x ^ 2) (Ioi 1) ↔ 1/2 < p := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop 1))
  have hR1 := (hR R le_rfl).2
  have hk := integrable_log_kernel_iff (a := -2 * p) (b := 1) (zero_lt_one.trans_le hR1)
    (add_pos_of_pos_of_nonneg one_pos (log_nonneg hR1))
  have htail : IntegrableOn (fun x => γ x ^ 2 / x ^ 2) (Ioi R) ↔ 1/2 < p := by
    refine Iff.trans (integrableOn_congr_fun ?_ measurableSet_Ioi)
      (hk.trans (by constructor <;> intro h <;> linarith))
    intro x hx
    obtain ⟨hex,hx1⟩ := hR x (mem_Ioi.mp hx).le
    dsimp only
    rw [hex, profile_sq_div p hx1]
  exact ⟨fun h => htail.mp (h.mono_set (Ioi_subset_Ioi hR1)), fun h => by
    rw [← Ioc_union_Ioi_eq_Ioi hR1]
    exact (integrableOn_sq_div_compact hm hn R).union (htail.mpr h)⟩

end Damping.LogWeights
