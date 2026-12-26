module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar comparison on a closed interval

For a potential quadratic growth term it is convenient to differentiate
the bounded quantity P / (1 + P). This avoids a first exit argument.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {P Q : ℝ → ℝ} {A t T : ℝ}

theorem growth_bound
    (hP : ∀ s ∈ Icc 0 T, HasDerivWithinAt P (Q s) (Icc 0 T) s)
    (hQ : ∀ s ∈ Icc 0 T, Q s ≤ A * P s)
    (ht : t ∈ Icc 0 T) : P t ≤ Real.exp (A*t) * P 0 := by
  let f := fun s => P s * Real.exp (-(A*s))
  let g := fun s => (Q s - A * P s) * Real.exp (-(A*s))
  have hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (g s) (Icc 0 T) s := by
    intro s hs
    have he := (((hasDerivWithinAt_id s (Icc 0 T)).const_mul A).neg).exp
    apply ((hP s hs).mul he).congr_deriv
    unfold g
    simp only [Pi.neg_apply, id_eq]
    ring
  have hanti : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
    · exact fun s hs => (hf s hs).continuousWithinAt
    · exact fun s hs => (hf s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hQ s (interior_subset hs)))
        (Real.exp_pos _).le
  have hh := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [f, mul_zero, Real.exp_zero, Real.exp_neg, ← div_eq_mul_inv, div_one] at hh
  rw [mul_comm (Real.exp _)]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hh

theorem quadratic_growth_bound
    (hP : ∀ s ∈ Icc 0 T, HasDerivWithinAt P (Q s) (Icc 0 T) s)
    (h₀ : ∀ s ∈ Icc 0 T, 0 ≤ P s)
    (hQ : ∀ s ∈ Icc 0 T, Q s ≤ A * (1 + P s) * P s)
    (ht : t ∈ Icc 0 T)
    (hsmall : 2 * Real.exp (A*t) * P 0 ≤ 1) :
    P t ≤ 2 * Real.exp (A*t) * P 0 := by
  let f := fun s => P s / (1 + P s)
  let g := fun s => Q s / (1 + P s)^2
  have hpos (s) (hs : s ∈ Icc 0 T) : 0 < 1 + P s := by
    linarith [h₀ s hs]
  have hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (g s) (Icc 0 T) s := by
    intro s hs
    have hh := hP s hs
    have hk := (hasDerivWithinAt_const s (Icc 0 T) (1:ℝ)).add hh
    refine (hh.div hk (hpos s hs).ne').congr_deriv ?_
    unfold g
    simp only [Pi.add_apply, zero_add]
    ring
  have hg : ∀ s ∈ Icc 0 T, g s ≤ A * f s := by
    intro s hs
    unfold g f
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (hpos s hs)) (hpos s hs)]
    exact (mul_le_mul_of_nonneg_right (hQ s hs) (hpos s hs).le).trans_eq (by ring)
  have h := growth_bound hf hg ht
  have hzero : 0 ∈ Icc (0:ℝ) T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hle : f 0 ≤ P 0 := by
    exact div_le_self (h₀ 0 hzero) (le_add_of_nonneg_right (h₀ 0 hzero))
  have hu := h.trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
  have hv := (div_le_iff₀ (hpos t ht)).mp hu
  linarith [mul_le_mul_of_nonneg_right hsmall (h₀ t ht)]

end Damping.Arcs
