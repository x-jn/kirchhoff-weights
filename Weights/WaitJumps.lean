module

public import Weights.WaitStairs

@[expose] public section

/-!
# The selected waits can have arbitrarily large successive ratios

A single staircase has a finite integral but produces arbitrarily large
ratios on every geometric grid, with every fixed look-ahead.
-/

noncomputable section
namespace Kirchhoff.Weights.Examples

open Filter Set

def jumpPoint (n : ℕ) : ℝ := 2 ^ (3 * (n+1)^2)

def jumpSize (n : ℕ) : ℝ := jumpPoint n * ((1 : ℝ)/2)^n

def jumps : ℝ → ℝ := stair jumpPoint jumpSize

private theorem jumpPoint_ge (n : ℕ) : 1 ≤ jumpPoint n :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

private theorem jumpPoint_mono : Monotone jumpPoint := by
  intro m n h
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))

private theorem jumpPoint_top : Tendsto jumpPoint atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by nlinarith : n ≤ 3*(n+1)^2)

private theorem jumpSize_nonneg (n : ℕ) : 0 ≤ jumpSize n :=
  mul_nonneg (zero_le_one.trans (jumpPoint_ge n)) (by positivity)

/-- The measure of the jumps in the integral test is exactly geometric. -/
theorem jumps_weight : IsWeight jumps ∧ FiniteWeight jumps := by
  refine ⟨stair_weight jumpPoint_top jumpSize_nonneg,
    (finite_stair_iff jumpPoint_top jumpPoint_ge jumpSize_nonneg).mpr ?_⟩
  refine summable_geometric_two.congr fun n => ?_
  exact (mul_div_cancel_left₀ _ (zero_lt_one.trans_le (jumpPoint_ge n)).ne').symm

private theorem jumps_below {x : ℝ} {n : ℕ} (h : x < jumpPoint (n+1)) :
    jumps x ≤ jumpPoint n * 2 := by
  calc
    _ ≤ ∑' m, jumpPoint n * ((1 : ℝ)/2)^m := by
      refine (stair_summable jumpPoint_top jumpSize x).tsum_le_tsum ?_
        (summable_geometric_two.mul_left _)
      intro m
      by_cases hm : x ∈ Ici (jumpPoint m)
      · have hmn : m ≤ n := le_of_not_gt fun h' =>
          (not_le.mpr h) ((jumpPoint_mono h').trans hm)
        rw [indicator_of_mem hm]
        exact mul_le_mul_of_nonneg_right (jumpPoint_mono hmn) (by positivity)
      rw [indicator_of_notMem hm]
      exact mul_nonneg (zero_le_one.trans (jumpPoint_ge _)) (by positivity)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]

private theorem jumps_above {y : ℝ} {n : ℕ} (h : jumpPoint n ≤ y) :
    jumpSize n ≤ jumps y := by
  have ht := stair_summable jumpPoint_top jumpSize y
  have hs := ht.le_tsum n fun m _ =>
    indicator_nonneg (fun _ _ => jumpSize_nonneg m) y
  rwa [indicator_of_mem (show y ∈ Ici (jumpPoint n) from h)] at hs

private theorem jumpPoint_rpow (n : ℕ) :
    jumpPoint n ^ (2/3:ℝ) = (2:ℝ) ^ (2*(n+1)^2) := by
  unfold jumpPoint
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

private theorem jumps_dominates {x y : ℝ} (hx : 1 ≤ x) {n : ℕ}
    (h : x < jumpPoint (n+1)) (h' : jumpPoint (n+1) ≤ y) :
    (2:ℝ)^n * augmented jumps x ≤ augmented jumps y := by
  have hu := Real.rpow_le_rpow (zero_le_one.trans hx) h.le (by norm_num : (0:ℝ) ≤ 2/3)
  rw [jumpPoint_rpow] at hu
  have h₁ : (2:ℝ)^n * (jumpPoint n * 2) * 2 ≤ jumpSize (n+1) := by
    rw [jumpSize, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    unfold jumpPoint
    rw [← pow_succ, ← pow_add, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h₂ : (2:ℝ)^n * 2 ^ (2*(n+1+1)^2) * 2 ≤ jumpSize (n+1) := by
    rw [jumpSize, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity),
      ← pow_add, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left (jumps_below h) (by positivity : (0:ℝ) ≤ 2^n)
  have h₄ := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^n)
  unfold augmented
  rw [mul_add]
  have hy := zero_le_one.trans ((jumpPoint_ge _).trans h')
  linarith only [h₁,h₂,h₃,h₄,jumps_above h', Real.rpow_nonneg hy (2/3:ℝ)]

private theorem crosses_jump {a R b : ℝ} (ha : 1 < a) (hR : 1 ≤ R)
    {k : ℕ} (h : scale R a k < b) :
    ∃ j, scale R a (j+k) < b ∧ b ≤ scale R a (j+1+k) := by
  classical
  have ht := (tendsto_scale hR ha).comp (tendsto_add_atTop_nat k)
  have he : ∃ j, b ≤ scale R a (j+k) := (ht.eventually (eventually_ge_atTop b)).exists
  have hm := Nat.find_spec he
  have hn : Nat.find he ≠ 0 := by
    intro hz
    rw [hz, zero_add] at hm
    exact not_le.mpr h hm
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hj] at hm
  exact ⟨j, lt_of_not_ge (Nat.find_min he (by omega : j < Nat.find he)), hm⟩

/-- There is no upper adjacent ratio bound even if the initial scale
and the shift are fixed after the weight. -/
theorem wait_jumps_unbounded {a R : ℝ} (ha : 1 < a) (hR : 1 ≤ R) (k : ℕ) (C : ℝ) :
    ∃ j, C * wait jumps a k R j < wait jumps a k R (j+1) := by
  obtain ⟨n,hn,hn'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop C)).and
      ((jumpPoint_top.comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_gt_atTop (scale R a k)))).exists
  obtain ⟨j,hj,hj'⟩ := crosses_jump ha hR hn'
  have hp := wait_pos jumps_weight.1.1 jumps_weight.2 ha k hR j
  refine ⟨j, (mul_lt_mul_of_pos_right hn hp).trans_le ?_⟩
  have hx := one_le_scale hR ha (j+k)
  have hxy := hj.le.trans hj'
  have hpos := augmented_pos jumps_weight.1.1
  have hi := augmented_integrable jumps_weight.2
  have ht := tail_antitoneOn hpos hi hx (hx.trans hxy) hxy
  unfold wait boost
  rw [← mul_div_assoc]
  exact div_le_div₀ (hpos _ (hx.trans hxy)).le (jumps_dominates hx hj hj')
    (Real.sqrt_pos.mpr (tail_pos hpos hi (hx.trans hxy))) (Real.sqrt_le_sqrt ht)

end Kirchhoff.Weights.Examples
