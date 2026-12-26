module

public import Damping.GrowthConsequences

@[expose] public section

/-!
# Localized weights in the damped extension argument

The scale at a node is Υⱼ / λⱼ. The geometric attenuation is measured from
the middle where a new edge is appended. At its last node the generation
may have changed. All bounds below also apply at that node.
-/

noncomputable section
namespace Damping.Extension

open Damping.Waits Finset Real

/-- Localized weight of a stage with new edge starting at node m. -/
def weight (r : ℕ → ℝ) (α δ : ℝ) (m s : ℕ) : ℝ :=
  r s * Real.exp (-α * ((m - s : ℕ) : ℝ)) + δ

variable {r : ℕ → ℝ} {α δ a R : ℝ} {m s t u L : ℕ}

theorem weight_pos (hr : 0 < r s) (hδ : 0 ≤ δ) :
    0 < weight r α δ m s :=
  add_pos_of_pos_of_nonneg (mul_pos hr (Real.exp_pos _)) hδ

theorem weight_after (hms : m ≤ s) :
    weight r α δ m s = r s + δ := by
  simp [weight, Nat.sub_eq_zero_of_le hms]

theorem radius_le_weight (hms : m ≤ s) (hδ : 0 ≤ δ) :
    r s ≤ weight r α δ m s := by
  rw [weight_after hms]
  exact le_add_of_nonneg_right hδ

theorem weight_le_twice (hr : 0 ≤ r s) (hα : 0 ≤ α) (hδ : δ ≤ r s) :
    weight r α δ m s ≤ 2 * r s := by
  have hx : Real.exp (-α * ((m - s : ℕ) : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  rw [weight, two_mul]
  exact add_le_add (mul_le_of_le_one_right hr hx) hδ

/-- The number of *complete* intervening generations controls the
decrease of the scale. The partial generation at the left contributes a. -/
theorem crossing_bound {k n : ℕ} (ha : 1 < a) (hα : 0 ≤ α)
    (hL : 2 * Real.log a ≤ α * L) (hgap : (k - 1) * L ≤ n) :
    a ^ k ≤ a * Real.exp (α * (n : ℝ) / 2) := by
  have ha0 := zero_lt_one.trans ha
  have hkn : (((k - 1 : ℕ) : ℝ) * L) ≤ n := by exact_mod_cast hgap
  have hk : (k : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 1 + (k - 1) by omega)
  have hx := mul_le_mul_of_nonneg_right hk (Real.log_nonneg ha.le)
  have hy := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) (k - 1))
  have hz := mul_le_mul_of_nonneg_left hkn hα
  have h : (k : ℝ) * Real.log a ≤ Real.log a + α * (n : ℝ) / 2 := by
    linarith only [hx, hy, hz]
  simpa only [Real.exp_natCast_mul, Real.exp_add, Real.exp_log ha0] using Real.exp_le_exp.mpr h

variable {U : ℕ → ℝ} {J : ℕ → ℕ}

/-- Localized part of the weight on the old prefix. -/
theorem old_decay (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hJ : Monotone J)
    (hα : 0 ≤ α) (hL : 2 * Real.log a ≤ α * L)
    (hus : u ≤ s) (hsm : s ≤ m)
    (hgap : (J s - J u - 1) * L ≤ s - u) :
    err U R a (J u) * Real.exp (-α * ((m - u : ℕ) : ℝ)) ≤
      a * Real.exp (-α * ((s - u : ℕ) : ℝ) / 2) *
        (err U R a (J s) * Real.exp (-α * ((m - s : ℕ) : ℝ))) := by
  have hstep := err_le_shift hR ha hmono (J u) (J s - J u)
  rw [Nat.add_sub_of_le (hJ hus)] at hstep
  have hratio := hstep.trans
    (mul_le_mul_of_nonneg_right (crossing_bound ha hα hL hgap) (err_pos hR ha hU _).le)
  refine (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le).trans_eq ?_
  have hmu : ((m-u : ℕ) : ℝ) = ((s-u : ℕ) : ℝ) + ((m-s : ℕ) : ℝ) := by
    exact_mod_cast (show m - u = (s - u) + (m - s) by omega)
  have he : Real.exp (α * ((s-u : ℕ) : ℝ) / 2) * Real.exp (-α * ((m-u : ℕ) : ℝ)) =
      Real.exp (-α * ((s-u : ℕ) : ℝ) / 2) * Real.exp (-α * ((m-s : ℕ) : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hmu]
    congr 1
    ring
  linear_combination a * err U R a (J s) * he

/-- All old weights are comparable to any later old weight from above.
No ratio assumption on consecutive long waits is involved. -/
theorem weight_old_le (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hJ : Monotone J)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hL : 2 * Real.log a ≤ α * L)
    (hus : u ≤ s) (hsm : s ≤ m)
    (hgap : (J s - J u - 1) * L ≤ s - u) :
    weight (fun i => err U R a (J i)) α δ m u ≤
      a * weight (fun i => err U R a (J i)) α δ m s := by
  have hx : Real.exp (-α * ((s-u : ℕ) : ℝ) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity)) (by norm_num))
  have ha0 := zero_lt_one.trans ha
  unfold weight
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left hδ ha.le)
  exact (old_decay hR ha hU hmono hJ hα hL hus hsm hgap).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha0.le hx)
      (mul_nonneg (err_pos hR ha hU _).le (Real.exp_pos _).le))

/-- Across the new edge there is at most one extra change of generation. -/
theorem weight_after_le (hR : 0 < R) (ha : 1 < a) (hU : ∀ j, 1 ≤ U j)
    (hmono : Monotone U) (hJ : Monotone J) (hδ : 0 ≤ δ)
    (hmu : m ≤ u) (hus : u ≤ s) (hstep : J s ≤ J m + 1) :
    weight (fun i => err U R a (J i)) α δ m u ≤
      a * weight (fun i => err U R a (J i)) α δ m s := by
  rw [weight_after hmu, weight_after (hmu.trans hus), mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left hδ ha.le)
  have hk := err_le_shift hR ha hmono (J u) (J s - J u)
  rw [Nat.add_sub_of_le (hJ hus)] at hk
  have hks : J s - J u ≤ 1 := by
    have := hJ hmu
    omega
  have hp : a ^ (J s - J u) ≤ a := by
    simpa using pow_le_pow_right₀ ha.le hks
  exact hk.trans (mul_le_mul_of_nonneg_right hp (err_pos hR ha hU _).le)

