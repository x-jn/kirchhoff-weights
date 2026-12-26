module

public import Weights.WaitChoice
public import Weights.Statement
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# From a common exponential initial tail to all powers and radii

The comparison is made at the actual frequency. It is uniform in every
upper frequency bound, in particular for points below a jump of the weight.
The finite exceptions and the exponential decay constants are chosen before
the radius and the polynomial power.
-/

noncomputable section
namespace Kirchhoff.Weights

open Filter Real
open scoped Topology

variable {φ : ℝ → ℝ} {a R μ C Θ q : ℝ} {k : ℕ}

/-- Compare against the boosted weight at any upper bound y, without
a continuity assumption or a bound on the size of a jump. -/
theorem augmented_le_boost (hw : IsWeight φ) (hf : FiniteWeight φ)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    augmented φ x ≤ √(tail (augmented φ) x) * boost (augmented φ) y := by
  have hp := augmented_pos hw.1
  have hi := augmented_integrable hf
  have hd := Real.sqrt_pos.mpr (tail_pos hp hi hx)
  calc
    _ = √(tail (augmented φ) x) * boost (augmented φ) x := by
      rw [boost, mul_div_cancel₀ _ hd.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (boost_monotoneOn hp (augmented_mono hw.2) hi hx (hx.trans hxy) hxy) hd.le

/-- A polynomial loss can be absorbed by the same term as the weight. -/
theorem log_le_augmented (hw : IsWeight φ) {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ 2 * augmented φ x := by
  have hx0 := zero_lt_one.trans_le hx
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx0 (2 / 3 : ℝ))
  rw [log_rpow hx0] at h
  unfold augmented
  linarith only [h, hw.1 x hx, rpow_nonneg hx0.le (2 / 3 : ℝ)]

/-- The threshold on x is independent of y. -/
theorem eventual_boost_absorption (hw : IsWeight φ) (hf : FiniteWeight φ)
    (hμ : 0 < μ) (hΘ : 0 < Θ) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, ∀ y ≥ x, Θ * φ x + q * log x ≤ μ * boost (augmented φ) y := by
  have ht := (tendsto_tail (augmented_integrable hf)).sqrt.const_mul (Θ + 2*q)
  rw [sqrt_zero, mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ), ht.eventually (ge_mem_nhds hμ)]
    with x hx hs y hxy
  have hg : φ x ≤ augmented φ x := le_add_of_nonneg_right
    (rpow_nonneg (zero_le_one.trans hx) _)
  have hp := boost_pos (augmented_pos hw.1) (augmented_integrable hf) (hx.trans hxy)
  calc
    _ ≤ Θ * augmented φ x + q * (2 * augmented φ x) :=
      add_le_add (mul_le_mul_of_nonneg_left hg hΘ.le)
        (mul_le_mul_of_nonneg_left (log_le_augmented hw hx) hq.le)
    _ = (Θ + 2*q) * augmented φ x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (augmented_le_boost hw hf hx hxy) (by positivity)
    _ = (Θ + 2*q) * √(tail (augmented φ) x) * boost (augmented φ) y :=
      (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hp.le

theorem eventual_boost_bound (hw : IsWeight φ) (hf : FiniteWeight φ)
    (hμ : 0 < μ) (hΘ : 0 < Θ) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, ∀ y ≥ x,
      exp (Θ * φ x) * x ^ q * exp (-μ * boost (augmented φ) y) ≤ 1 / x ^ 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventual_boost_absorption hw hf hμ hΘ
    (show 0 < q+2 by positivity)] with x hx h y hy
  rw [le_div_iff₀ (sq_pos_of_pos hx), rpow_def_of_pos hx, ← Real.rpow_two x,
    rpow_def_of_pos hx, ← exp_add, ← exp_add, ← exp_add, exp_le_one_iff]
  linarith only [h y hy]

/-- General series comparison with a possibly sparse set of occupied modes. -/
theorem summable_of_wait_tail (hw : IsWeight φ) (hf : FiniteWeight φ)
    {ω M : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hs : Summable (fun n => 1 / ω n ^ 2)) (hM : ∀ n, 0 ≤ M n)
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (h : ∀ᶠ n in atTop, M n = 0 ∨ ∃ j, ω n ≤ scale R a (j+k) ∧
      M n ≤ C * exp (-μ * wait φ a k R j)) (hΘ : 0 < Θ) (hq : 0 < q) :
    Summable (fun n => exp (Θ * φ (ω n)) * ω n ^ q * M n) := by
  refine Summable.of_norm_bounded_eventually (hs.mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h, hω.eventually (eventually_gt_atTop (0:ℝ)),
    hω.eventually (eventual_boost_bound hw hf hμ hΘ hq)] with n hn hp hb
  have hn' := hM n
  rw [Real.norm_of_nonneg (by positivity)]
  rcases hn with hz | ⟨j, hj, hj'⟩
  · rw [hz, mul_zero]
    positivity
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hj' (by positivity)
    _ = C * (exp (Θ * φ (ω n)) * ω n ^ q * exp (-μ * wait φ a k R j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ hj) hC

/-- The allowed finite exceptions include the initial active labels and F₁. -/
theorem allData_of_wait_tail (hw : IsWeight φ) (hf : FiniteWeight φ)
    {f g : ℝ → ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (h : ∀ᶠ n in atTop, (coeff f n = 0 ∧ coeff g n = 0) ∨
      ∃ j, freq n ≤ scale R a (j+k) ∧
        coeff f n ^ 2 + coeff g n ^ 2 ≤ C * exp (-μ * wait φ a k R j)) :
    AllData φ f g := by
  have ht : Tendsto freq atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  intro Θ q hΘ hq
  refine summable_of_wait_tail (a := a) (R := R) (k := k) hw hf ht hs
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hC hμ ?_ hΘ hq
  filter_upwards [h] with n hn
  exact hn.imp_left fun hz => by simp [hz.1, hz.2]

/-- Direct version for a common bound on the two absolute amplitudes.
There is no requirement on any prescribed finite set of initial modes. -/
theorem allData_of_prepared (hw : IsWeight φ) (hf : FiniteWeight φ)
    {f g : ℝ → ℝ} (hμ : 0 < μ)
    (h : ∀ᶠ n in atTop, (coeff f n = 0 ∧ coeff g n = 0) ∨
      ∃ j, freq n ≤ scale R a (j+k) ∧
        |coeff f n| + |coeff g n| ≤ C * exp (-μ * wait φ a k R j)) :
    AllData φ f g := by
  refine allData_of_wait_tail (R := R) (a := a) (k := k) hw hf
    (sq_nonneg C) (show 0 < 2*μ by positivity) ?_
  filter_upwards [h] with n hn
  rcases hn with hz | ⟨j, hj, hj'⟩
  · exact Or.inl hz
  refine Or.inr ⟨j, hj, ?_⟩
  calc
    _ ≤ (|coeff f n| + |coeff g n|) ^ 2 := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ (C * exp (-μ * wait φ a k R j)) ^ 2 := pow_le_pow_left₀ (by positivity) hj' 2
    _ = _ := by
      rw [mul_pow, sq (exp _), ← exp_add]
      ring_nf

end Kirchhoff.Weights
