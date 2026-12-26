module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Logarithmic tests in Sections 1 and 3

We work on the frequency ray starting at 1. The functions in this file are
defined on all real numbers for convenience. None of the estimates at
infinity use values at nonpositive frequencies.
-/

noncomputable section

open Set Real Filter MeasureTheory

namespace Damping.LogWeights

/-- The exact integral test after the substitution `y = b + log x`. -/
theorem integrable_log_kernel_iff {a b r : ℝ} (hr : 0 < r) (hb : 0 < b + log r) :
    IntegrableOn (fun x : ℝ => x⁻¹ * (b + log x) ^ a) (Ioi r) ↔ a < -1 := by
  have him : (fun y : ℝ => b + y) '' Ioi (log r) = Ioi (b + log r) := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact add_lt_add_right hz b
    · intro hy
      exact ⟨y - b, by linarith, by ring⟩
  have hshift := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := fun y : ℝ => b + y) (f' := fun _ => 1)
    (measurableSet_Ioi (a := log r))
    (fun y _ => ((hasDerivAt_id' y).const_add b).hasDerivWithinAt)
    (fun _ _ _ _ h => add_left_cancel h) (fun y : ℝ => y ^ a)
  rw [him, integrableOn_Ioi_rpow_iff hb] at hshift
  simp only [abs_one, one_smul] at hshift
  simpa only [smul_eq_mul] using
    (integrableOn_comp_log_Ioi (fun y => (b + y) ^ a) hr).trans hshift.symm

/-- Monotonicity for a power multiplied by a shifted logarithmic power.
The sign condition is the numerator of its logarithmic derivative. -/
theorem log_power_mono {a b c r : ℝ} (hr : 0 < r)
    (hpos : ∀ x ≥ r, 0 < b + log x)
    (hsign : ∀ x ≥ r, 0 ≤ a * (b + log x) + c) :
    MonotoneOn (fun x : ℝ => x ^ a * (b + log x) ^ c) (Ici r) := by
  let d := fun x : ℝ => x ^ (a - 1) * (b + log x) ^ (c - 1) * (a * (b + log x) + c)
  have hd : ∀ x ∈ Ici r, HasDerivAt (fun y => y ^ a * (b + log y) ^ c) (d x) x := by
    intro x hx
    have hx' := hr.trans_le (mem_Ici.mp hx)
    have hbx := hpos x hx
    convert (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx'.ne')).mul
      (((Real.hasDerivAt_log hx'.ne').const_add b).rpow_const (p := c) (Or.inl hbx.ne')) using 1
    dsimp [d]
    rw [Real.rpow_sub_one hx'.ne', Real.rpow_sub_one hbx.ne']
    field_simp
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hxr := mem_Ici.mp (interior_subset hx)
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (hr.trans_le hxr).le _)
      (Real.rpow_nonneg (hpos x hxr).le _)) (hsign x hxr)

/-- A single weight for all orders above the critical one. -/
def weight (σ x : ℝ) : ℝ := x ^ (1 - 2 * σ) / (4 + log x) ^ 2

theorem weight_nonneg {σ x : ℝ} (hx : 1 ≤ x) : 0 ≤ weight σ x := by
  exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (sq_nonneg _)

theorem weight_mono {σ : ℝ} (hσ : σ ≤ 1/4) : MonotoneOn (weight σ) (Ici 1) := by
  have hpos : ∀ x : ℝ, 1 ≤ x → 0 < 4 + log x := fun x hx => by
    linarith [log_nonneg hx]
  have hmono := log_power_mono (a := 1 - 2*σ) (c := -2) zero_lt_one hpos
    (fun x hx => by nlinarith [log_nonneg hx])
  intro x hx y hy hxy
  simpa only [weight, Real.rpow_neg (hpos x hx).le, Real.rpow_neg (hpos y hy).le,
    Real.rpow_two, div_eq_mul_inv] using hmono hx hy hxy

/-- Exact power cancellation in the weighted criterion. -/
theorem log_weight_integrable_iff (σ p : ℝ) :
    IntegrableOn (fun x : ℝ =>
      (x ^ (1 - 2 * σ) / (4 + log x) ^ p) * x ^ (2 * σ - 2)) (Ioi 1) ↔ 1 < p := by
  have hk := integrable_log_kernel_iff (a := -p) (b := 4) zero_lt_one (by simp)
  refine Iff.trans (integrableOn_congr_fun ?_ measurableSet_Ioi) (hk.trans neg_lt_neg_iff)
  intro x hx
  have hx1 := mem_Ioi.mp hx
  have hx0 := zero_lt_one.trans hx1
  have hb : 0 ≤ 4 + log x := by linarith [log_nonneg hx1.le]
  dsimp only
  rw [div_mul_eq_mul_div, ← Real.rpow_add hx0, show 1 - 2*σ + (2*σ - 2) = -1 by ring,
    Real.rpow_neg_one, Real.rpow_neg hb, div_eq_mul_inv]

theorem weight_integrable (σ : ℝ) :
    IntegrableOn (fun x => weight σ x * x ^ (2 * σ - 2)) (Ioi 1) := by
  simpa only [weight, Real.rpow_two] using
    (log_weight_integrable_iff σ 2).mpr (by norm_num)

end Damping.LogWeights
