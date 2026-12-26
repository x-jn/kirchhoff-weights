module

public import Weights.TailIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sampling monotone weights on geometric frequency scales

The estimate compares a term to the whole interval immediately to its right.
It therefore applies to arbitrary jumps, including jumps at sample points.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

def scale (R a : ℝ) (j : ℕ) : ℝ := R * a ^ j

variable {R a : ℝ} {f : ℝ → ℝ}

@[simp] theorem scale_zero (R a : ℝ) : scale R a 0 = R := by simp [scale]

theorem scale_add (R a : ℝ) (i j : ℕ) : scale R a (i + j) = scale R a i * a ^ j := by
  rw [scale, scale, pow_add, mul_assoc]

theorem scale_succ (R a : ℝ) (i : ℕ) : scale R a (i + 1) = scale R a i * a := by
  rw [scale_add, pow_one]

theorem scale_mono (hR : 1 ≤ R) (ha : 1 < a) : Monotone (scale R a) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hij) (zero_le_one.trans hR)

theorem le_scale (hR : 1 ≤ R) (ha : 1 < a) (j : ℕ) : R ≤ scale R a j :=
  (scale_zero R a).ge.trans (scale_mono hR ha (Nat.zero_le j))

theorem one_le_scale (hR : 1 ≤ R) (ha : 1 < a) (j : ℕ) : 1 ≤ scale R a j :=
  hR.trans (le_scale hR ha j)

theorem scale_pos (hR : 1 ≤ R) (ha : 1 < a) (j : ℕ) : 0 < scale R a j :=
  zero_lt_one.trans_le (one_le_scale hR ha j)

theorem tendsto_scale (hR : 1 ≤ R) (ha : 1 < a) : Tendsto (scale R a) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop (zero_lt_one.trans_le hR)

/-- The contribution of a constant height over a terminal ray. -/
theorem weight_const_mass (c : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => c / t ^ 2) (Ici x) ∧
      (∫ t in Ici x, c / t ^ 2) = c / x := by
  have he : (fun t : ℝ => c / t ^ 2) = (fun t : ℝ => c * t ^ (-2 : ℝ)) := by
    funext t
    rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [he, integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  have h : (-2 : ℝ) < -1 := by norm_num
  refine ⟨(integrableOn_Ioi_rpow_of_lt h hx).const_mul c, ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt h hx, show (-2 : ℝ) + 1 = -1 by norm_num,
    Real.rpow_neg_one, neg_div_neg_eq, div_one, div_eq_mul_inv]

/-- Sharp lower estimate on a single frequency block. -/
theorem sample_block (hm : MonotoneOn f (Ici 1))
    (hf : IntegrableOn (fun t => f t / t ^ 2) (Ici 1))
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    f x / x - f x / y ≤ tail f x - tail f y := by
  obtain ⟨hc, hi⟩ := weight_const_mass (f x) (zero_lt_one.trans_le hx)
  have hj := (weight_const_mass (f x) (zero_lt_one.trans_le (hx.trans hxy))).2
  have hg := hf.mono_set (Ici_subset_Ici.mpr hx)
  rw [← hi, ← hj, tail, tail, intervalIntegral.integral_Ici_sub_Ici hc hxy,
    intervalIntegral.integral_Ici_sub_Ici hg hxy]
  refine setIntegral_mono_on (hc.mono_set Ico_subset_Ici_self)
    (hg.mono_set Ico_subset_Ici_self) measurableSet_Ico ?_
  intro t ht
  exact div_le_div_of_nonneg_right (hm hx (hx.trans ht.1) ht.1) (sq_nonneg t)

/-- The shift cost is fixed before the initial scale is sent to infinity. -/
theorem sampling_bound (hn : ∀ x ∈ Ici (1:ℝ), 0 ≤ f x)
    (hm : MonotoneOn f (Ici 1)) (hf : IntegrableOn (fun t => f t / t ^ 2) (Ici 1))
    (hR : 1 ≤ R) (ha : 1 < a) (k : ℕ) :
    Summable (fun j => f (scale R a (j + k)) / scale R a j) ∧
      (∑' j, f (scale R a (j + k)) / scale R a j) ≤
        (a ^ (k + 1) / (a - 1)) * tail f R := by
  let C := a ^ (k + 1) / (a - 1)
  have ha0 := zero_lt_one.trans ha
  have ha1 := sub_pos.mpr ha
  have hC : 0 < C := div_pos (pow_pos ha0 _) ha1
  have hnn (j : ℕ) : 0 ≤ f (scale R a (j + k)) / scale R a j :=
    div_nonneg (hn _ (one_le_scale hR ha _)) (scale_pos hR ha _).le
  have hstep (j : ℕ) :
      f (scale R a (j + k)) / scale R a j ≤
        C * (tail f (scale R a (j + k)) - tail f (scale R a (j + 1 + k))) := by
    have hz := scale_pos hR ha j
    have hx := one_le_scale hR ha (j + k)
    have hxy := scale_mono hR ha (Nat.add_le_add_right (Nat.le_succ j) k)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sample_block hm hf hx hxy) hC.le)
    generalize f (scale R a (j + k)) = v
    rw [show j + 1 + k = j + k + 1 by omega, scale_succ, scale_add]
    unfold C
    rw [pow_succ]
    field_simp
  have hnonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ tail f x :=
    setIntegral_nonneg measurableSet_Ici fun t ht =>
      div_nonneg (hn _ (hx.trans ht)) (sq_nonneg _)
  have hfirst : tail f (scale R a k) ≤ tail f R := by
    have hk := le_scale hR ha k
    have h := div_le_div_of_nonneg_left (hn _ hR) (zero_lt_one.trans_le hR) hk
    exact sub_nonneg.mp ((sub_nonneg.mpr h).trans (sample_block hm hf hR hk))
  have partial_bound (n : ℕ) :
      (∑ j ∈ Finset.range n, f (scale R a (j + k)) / scale R a j) +
        C * tail f (scale R a (n + k)) ≤ C * tail f R := by
    induction n with
    | zero => simpa using mul_le_mul_of_nonneg_left hfirst hC.le
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep n]
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, f (scale R a (j + k)) / scale R a j) ≤ C * tail f R :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hC.le (hnonneg (one_le_scale hR ha _))))
      (partial_bound n)
  exact ⟨summable_of_sum_range_le hnn hsum, Real.tsum_le_of_sum_range_le hnn hsum⟩

theorem sampling_tendsto_zero (hn : ∀ x ∈ Ici (1:ℝ), 0 ≤ f x)
    (hm : MonotoneOn f (Ici 1)) (hf : IntegrableOn (fun t => f t / t ^ 2) (Ici 1))
    (ha : 1 < a) (k : ℕ) :
    Tendsto (fun R => ∑' j, f (scale R a (j + k)) / scale R a j) atTop (𝓝 0) := by
  have h := (tendsto_tail hf).const_mul (a ^ (k + 1) / (a - 1))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact tsum_nonneg fun j =>
      div_nonneg (hn _ (one_le_scale hR ha _)) (scale_pos hR ha _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (sampling_bound hn hm hf hR ha k).2

end Kirchhoff.Weights
