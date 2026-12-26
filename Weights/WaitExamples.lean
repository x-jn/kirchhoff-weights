module

public import Weights.WaitSchedule
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Regression weights for the integral threshold

A constant extension below a specified cutoff preserves the tail and
makes both families nondecreasing for every real exponent.
-/

noncomputable section
namespace Kirchhoff.Weights.Examples

open Real Set MeasureTheory Filter

theorem zero_weight : IsWeight (fun _ => 0) ∧ FiniteWeight (fun _ => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, ?_⟩
  simp only [FiniteWeight, zero_div]
  exact integrableOn_zero

/-- A jump at an arbitrary point, with no restriction on the jump size. -/
def step (b H : ℝ) (x : ℝ) := if x < b then 0 else H

theorem step_weight (b : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IsWeight (step b H) ∧ FiniteWeight (step b H) := by
  have hn (x : ℝ) : 0 ≤ step b H x := by unfold step; split <;> first | exact hH | exact le_rfl
  have hm : Monotone (step b H) := by
    intro x y hxy
    unfold step
    split_ifs <;> first | exact le_rfl | exact hH | linarith
  refine ⟨⟨fun x _ => hn x, hm.monotoneOn _⟩, ?_⟩
  have hi : IntegrableOn (fun x : ℝ => H * x ^ (-2 : ℝ)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul H
  refine hi.mono' (hm.measurable.div (measurable_id.pow_const (2:ℕ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [norm_of_nonneg (div_nonneg (hn x) (sq_nonneg _)), Real.rpow_neg_ofNat, zpow_neg,
    zpow_ofNat, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  unfold step
  split <;> first | exact hH | exact le_rfl

private theorem constant_below_iff {f : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b) :
    FiniteWeight (fun x => f (max b x)) ↔
      IntegrableOn (fun x => f x / x^2) (Ioi b) := by
  have h : IntegrableOn (fun x => f (max b x) / x ^ 2) (Icc 1 b) := by
    have hc : ContinuousOn (fun x => f b / x ^ 2) (Icc 1 b) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun x hx => pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne')
    refine hc.integrableOn_Icc.congr_fun ?_ measurableSet_Icc
    intro x hx
    simp only [max_eq_left hx.2]
  unfold FiniteWeight
  rw [← Icc_union_Ioi_eq_Ici hb, integrableOn_union, and_iff_right h]
  apply integrableOn_congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [max_eq_right (mem_Ioi.mp hx).le]

private theorem logarithm_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (log y - log x) ≤ y - x := by
  have hy := hx.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  refine (mul_le_mul_of_nonneg_left h hx.le).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]

private theorem gap_of_exp {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ x) :
    p * (log y - log x) ≤ y - x :=
  (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (log_le_log hx hxy))).trans
    (logarithm_gap hx hxy)

/-- Single logarithm. At p=2 the cutoff is 1. -/
def logPower (p : ℝ) (x : ℝ) : ℝ :=
  let z := max (exp (max 0 (p - 2))) x
  z / (2 + log z) ^ p

private theorem log_bounds {p x : ℝ} (hx : exp (max 0 (p - 2)) ≤ x) :
    0 < x ∧ 0 < 2 + log x ∧ p ≤ 2 + log x := by
  have he := log_le_log (exp_pos _) hx
  rw [log_exp] at he
  exact ⟨(exp_pos _).trans_le hx, by linarith [le_max_left 0 (p-2)],
    by linarith [le_max_right 0 (p-2)]⟩

theorem logPower_weight (p : ℝ) : IsWeight (logPower p) := by
  let b := exp (max 0 (p - 2))
  have hs (x : ℝ) := log_bounds (p := p) (le_max_left b x)
  constructor
  · intro x _
    exact (div_pos (hs x).1 (rpow_pos_of_pos (hs x).2.1 p)).le
  intro x _ y _ hxy
  have hx := hs x
  have hy := hs y
  have h := gap_of_exp hx.2.1
    (add_le_add (le_refl 2) (log_le_log hx.1 (max_le_max_left b hxy))) hx.2.2
  apply (log_le_log_iff (div_pos hx.1 (rpow_pos_of_pos hx.2.1 p))
    (div_pos hy.1 (rpow_pos_of_pos hy.2.1 p))).mp
  rw [log_div hx.1.ne' (rpow_pos_of_pos hx.2.1 p).ne',
    log_div hy.1.ne' (rpow_pos_of_pos hy.2.1 p).ne',
    log_rpow hx.2.1, log_rpow hy.2.1]
  linarith only [h]

private theorem shifted_power_tail (p : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun x : ℝ => (x / (2 + log x) ^ p) / x ^ 2) (Ioi b) ↔ 1 < p := by
  have hb0 := zero_lt_one.trans_le hb
  have hd : ∀ x ∈ Ioi b, HasDerivWithinAt (fun x => 2 + log x) x⁻¹ (Ioi b) x :=
    fun _ hx => ((Real.hasDerivAt_log (hb0.trans hx).ne').const_add 2).hasDerivWithinAt
  have hm : MonotoneOn (fun x => 2 + log x) (Ioi b) :=
    fun _ hx _ _ hxy => add_le_add le_rfl (log_le_log (hb0.trans hx) hxy)
  have him : (fun x => 2 + log x) '' (Ioi b) = Ioi (2 + log b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact add_lt_add_right (log_lt_log hb0 hx) _
    · intro hy
      have hl : log b < y - 2 := by linarith only [mem_Ioi.mp hy]
      exact ⟨exp (y-2), (Real.log_lt_iff_lt_exp hb0).mp hl, by simp only [log_exp]; ring⟩
  have hpos : 0 < 2 + log b := by linarith [log_nonneg hb]
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm (fun t => t ^ (-p))
  rw [him, integrableOn_Ioi_rpow_iff hpos, neg_lt_neg_iff] at h
  rw [h]
  refine integrableOn_congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx0 := hb0.trans hx
  have hx1 : 0 ≤ 2 + log x := by linarith [log_nonneg (hb.trans (mem_Ioi.mp hx).le)]
  simp only [smul_eq_mul, rpow_neg hx1]
  field_simp

theorem finite_logPower_iff (p : ℝ) : FiniteWeight (logPower p) ↔ 1 < p := by
  have hb : 1 ≤ exp (max 0 (p - 2)) := Real.one_le_exp (le_max_left _ _)
  exact (constant_below_iff (f := fun x => x / (2 + log x)^p) hb).trans
    (shifted_power_tail p hb)

/-- The second logarithm is positive at and above the chosen cutoff. -/
def iterLogPower (p : ℝ) (x : ℝ) : ℝ :=
  let z := max (exp (exp (max 1 p))) x
  z / (log z * (log (log z)) ^ p)

private theorem iter_bounds {p x : ℝ} (hx : exp (exp (max 1 p)) ≤ x) :
    0 < x ∧ 2 ≤ log x ∧ 0 < log (log x) ∧ p ≤ log (log x) := by
  have he := log_le_log (exp_pos _) hx
  rw [log_exp] at he
  have he' := log_le_log (exp_pos _) he
  rw [log_exp] at he'
  have h2 : 2 ≤ log x := by
    linarith only [le_max_left 1 p, Real.add_one_le_exp (max 1 p), he]
  exact ⟨(exp_pos _).trans_le hx, h2, zero_lt_one.trans_le ((le_max_left _ _).trans he'),
    (le_max_right _ _).trans he'⟩

theorem iterLogPower_weight (p : ℝ) : IsWeight (iterLogPower p) := by
  let b := exp (exp (max 1 p))
  have hs (x : ℝ) := iter_bounds (p := p) (le_max_left b x)
  have hL (x : ℝ) : 0 < log (max b x) := by linarith only [(hs x).2.1]
  have hD (x : ℝ) : 0 < log (max b x) * log (log (max b x)) ^ p :=
    mul_pos (hL x) (rpow_pos_of_pos (hs x).2.2.1 _)
  constructor
  · intro x _
    exact (div_pos (hs x).1 (hD x)).le
  intro x _ y _ hxy
  have hx := hs x
  have hy := hs y
  have hLxy := log_le_log hx.1 (max_le_max_left b hxy)
  have h₁ := gap_of_exp (hL x) hLxy hx.2.1
  have h₂ := gap_of_exp hx.2.2.1 (log_le_log (hL x) hLxy) hx.2.2.2
  apply (log_le_log_iff (div_pos hx.1 (hD x)) (div_pos hy.1 (hD y))).mp
  rw [log_div hx.1.ne' (hD x).ne', log_div hy.1.ne' (hD y).ne',
    log_mul (hL x).ne' (rpow_pos_of_pos hx.2.2.1 p).ne',
    log_mul (hL y).ne' (rpow_pos_of_pos hy.2.2.1 p).ne',
    log_rpow hx.2.2.1, log_rpow hy.2.2.1]
  linarith only [h₁, h₂]

private theorem iter_power_tail (p : ℝ) {b : ℝ} (hb : 0 < b)
    (hL : 0 < log b) (hLL : 0 < log (log b)) :
    IntegrableOn (fun x : ℝ => (x / (log x * log (log x) ^ p)) / x ^ 2) (Ioi b) ↔ 1 < p := by
  have h := (integrableOn_comp_log_Ioi (fun t => t⁻¹ * log t ^ (-p)) hb)
  have h' := (integrableOn_comp_log_Ioi (fun t => t ^ (-p)) hL)
  simp only [smul_eq_mul] at h h'
  rw [h', integrableOn_Ioi_rpow_iff hLL, neg_lt_neg_iff] at h
  rw [← h]
  refine integrableOn_congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx0 := hb.trans hx
  have hx1 := hL.trans (log_lt_log hb hx)
  have hx2 := hLL.trans (log_lt_log hL (log_lt_log hb hx))
  simp only [rpow_neg hx2.le]
  field_simp

theorem finite_iterLogPower_iff (p : ℝ) : FiniteWeight (iterLogPower p) ↔ 1 < p := by
  let b := exp (exp (max 1 p))
  have hb : 1 ≤ b := Real.one_le_exp (exp_pos _).le
  have h := iter_bounds (p := p) (x := b) le_rfl
  exact (constant_below_iff (f := fun x => x / (log x * log (log x) ^ p)) hb).trans
    (iter_power_tail p h.1 (by linarith only [h.2.1]) h.2.2.1)

end Kirchhoff.Weights.Examples
