module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric blocks and a summability estimate

These estimates use real integrals only after establishing integrability on
each half-open block. In particular the improper integral criterion is
expressed by `IntegrableOn`, not by a value assigned to a divergent integral.
-/

@[expose] public section

open MeasureTheory Set

namespace Damping.Dini

/-- A nonnegative sequence driven by summable increments and a fixed
contraction is summable. -/
theorem summable_of_contraction {b f : ℕ → ℝ} {q : ℝ}
    (hb : ∀ j, 0 ≤ b j) (hf : ∀ j, 0 ≤ f j) (hq : q < 1)
    (hstep : ∀ j, b (j + 1) ≤ q * b j + f j) (hs : Summable f) :
    Summable b := by
  refine summable_of_sum_range_le hb (c := (b 0 + ∑' j, f j) / (1 - q)) fun N => ?_
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  have aux : ∑ j ∈ Finset.range N, (b (j + 1) - b j) ≤
      ∑ j ∈ Finset.range N, (f j - (1 - q) * b j) := by
    apply Finset.sum_le_sum
    intro j _
    linarith only [hstep j]
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at aux
  have partial_bound := hs.sum_le_tsum (Finset.range N) (fun j _ => hf j)
  linarith only [aux, partial_bound, hb N]

/-- The dyadic blocks cover the full integration domain, including every
right endpoint and excluding the base point. -/
theorem iUnion_dyadic :
    (⋃ j : ℕ, Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) = Ioi 1 := by
  have ub : ¬ BddAbove (range (fun j : ℕ => (2 : ℝ) ^ j)) :=
    not_bddAbove_iff.2 fun x => Set.exists_range_iff.2 <|
      pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have low : ∀ j : ℕ, (2 : ℝ) ^ (⊥ : ℕ) ≤ 2 ^ j := by
    intro j
    change (2 : ℝ) ^ 0 ≤ 2 ^ j
    rw [pow_zero]
    exact one_le_pow₀ (by norm_num)
  simpa using iUnion_Ioc_map_succ_eq_Ioi low ub

/-- Upper condensation bound. Monotonicity suffices even at atoms of the
distributional derivative of `F`. -/
theorem integrableOn_of_summable_dyadic {F : ℝ → ℝ}
    (hF : MonotoneOn F (Ici 1)) (h0 : ∀ x ≥ 1, 0 ≤ F x)
    (hs : Summable (fun j : ℕ => F (2 ^ j) / 2 ^ j)) :
    IntegrableOn (fun x => F x / x ^ 2) (Ioi 1) := by
  rw [← iUnion_dyadic]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro j
    have hL : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hsub : Icc ((2 : ℝ) ^ j) (2 ^ (j + 1)) ⊆ Ici 1 :=
      fun _ hx => hL.trans hx.1
    have hInt : IntegrableOn F (Icc ((2 : ℝ) ^ j) (2 ^ (j + 1))) :=
      (hF.mono hsub).integrableOn_isCompact isCompact_Icc
    have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹)
        (Icc ((2 : ℝ) ^ j) (2 ^ (j + 1))) := by
      apply (continuousOn_id.pow 2).inv₀
      intro x hx
      exact pow_ne_zero _ (zero_lt_one.trans_le (hsub hx)).ne'
    simpa only [div_eq_mul_inv] using
      (hInt.mul_continuousOn hcont isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have hshift := (summable_nat_add_iff 1).2 hs
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_) (hshift.mul_left 2)
    have hL : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hLR : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := by rw [pow_succ]; linarith
    have hpos : 0 < (2 : ℝ) ^ j := zero_lt_one.trans_le hL
    have hfin : volume (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    rw [← Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    refine (norm_setIntegral_le_of_norm_le_const (C := F (2 ^ (j + 1)) / (2 ^ j) ^ 2)
      hfin ?_).trans ?_
    · intro x hx
      have hx1 := hL.trans hx.1.le
      have hx0 := hpos.trans hx.1
      rw [norm_norm, Real.norm_of_nonneg (div_nonneg (h0 _ hx1) (sq_nonneg _))]
      exact div_le_div₀ (h0 _ (hL.trans hLR)) (hF hx1 (hL.trans hLR) hx.2)
        (sq_pos_of_pos hpos) ((sq_le_sq₀ hpos.le hx0.le).2 hx.1.le)
    · rw [Real.volume_real_Ioc_of_le hLR, pow_succ]
      field_simp
      exact le_of_eq (by ring)

end Damping.Dini
