module

public import Weights.DomainCalculus
public import Weights.DomainResolvent

/-!
# Continuous spectral cutoffs for the bounded transform

A single real unit quasimode makes a parabolic cutoff around its frequency
nonzero. Its image is orthogonal to images of cutoffs on disjoint bands.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open scoped InnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E}

theorem shiftedInverse_unit (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    IsUnitOperator (shiftedInverse hA hn) where
  symm := shiftedInverse_symm hA hn
  nonneg := shiftedInverse_pos hA hn
  upper x := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (shiftedInverse hA hn x) x
    rw [Real.norm_eq_abs] at h
    rw [sq]
    exact ((le_abs_self _).trans h).trans
      (mul_le_mul_of_nonneg_right (shiftedInverse_bound hA hn x) (norm_nonneg _))

namespace IsUnitOperator

variable {T : E →L[ℝ] E}

/-- A continuous cutoff positive precisely in a relative open interval. -/
def bump (r ε : ℝ) : C(I, ℝ) :=
  ⟨fun t => max 0 (ε ^ 2 - ((t : ℝ) - r) ^ 2), by fun_prop⟩

theorem bump_ne_zero {r ε : ℝ} (hε : 0 < ε) (t : I) :
    bump r ε t ≠ 0 ↔ |(t : ℝ) - r| < ε := by
  change max 0 (ε ^ 2 - ((t : ℝ) - r) ^ 2) ≠ 0 ↔ _
  constructor
  · intro h
    have ht : 0 < ε ^ 2 - ((t : ℝ) - r) ^ 2 :=
      lt_of_not_ge fun hle => h (max_eq_left hle)
    exact (sq_lt_sq.mp (sub_pos.mp ht)).trans_eq (abs_of_pos hε)
  · intro h hh
    have hs := sq_lt_sq.mpr (show |(t : ℝ) - r| < |ε| by rwa [abs_of_pos hε])
    have ht := le_max_right (0 : ℝ) (ε ^ 2 - ((t : ℝ) - r) ^ 2)
    rw [hh] at ht
    exact (sub_pos.mpr hs).not_ge ht

private theorem bump_le (r ε : ℝ) (t : I) :
    (ContinuousMap.const I (ε ^ 2) - (coordinate - ContinuousMap.const I r) ^ 2) t ≤
      bump r ε t :=
  le_max_right _ _

theorem bump_positive (h : IsUnitOperator T) {r ε : ℝ} {x : E} (hx : ‖x‖ = 1)
    (he : ‖T x - r • x‖ < ε) : 0 < ⟪h.calculus (bump r ε) x, x⟫_ℝ := by
  refine lt_of_lt_of_le ?_ (h.calculus_mono (bump_le r ε) x)
  rw [map_sub]
  change 0 < ⟪h.calculus (ContinuousMap.const I (ε ^ 2)) x -
    h.calculus ((coordinate - ContinuousMap.const I r) ^ 2) x, x⟫_ℝ
  rw [inner_sub_left, calculus_const, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hx, one_pow, mul_one, ← h.calculus_norm_sq, map_sub, h.calculus_coordinate]
  change 0 < ε ^ 2 - ‖T x - h.calculus (ContinuousMap.const I r) x‖ ^ 2
  rw [h.calculus_const]
  exact sub_pos.mpr (pow_lt_pow_left₀ he (norm_nonneg _) (by decide))

theorem bump_nonzero (h : IsUnitOperator T) {r ε : ℝ} {x : E} (hx : ‖x‖ = 1)
    (he : ‖T x - r • x‖ < ε) : h.calculus (bump r ε) x ≠ 0 := by
  intro hz
  have hp := h.bump_positive hx he
  rw [hz, inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem calculus_disjoint (h : IsUnitOperator T) {f g : C(I, ℝ)}
    (hd : ∀ t, f t ≠ 0 → g t = 0) (x y : E) :
    ⟪h.calculus f x, h.calculus g y⟫_ℝ = 0 := by
  have hh : f * g = 0 := by
    ext t
    change f t * g t = 0
    by_cases ht : f t = 0
    · rw [ht, zero_mul]
    · rw [hd t ht, mul_zero]
  rw [h.calculus_inner, hh, map_zero]
  exact inner_zero_left _

end IsUnitOperator

theorem shiftedInverse_bump (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {s : ℝ} (hs : s ∈ operatorSpectrum A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, (shiftedInverse_unit hA hn).calculus
      (IsUnitOperator.bump (1 + s)⁻¹ ε) x ≠ 0 := by
  obtain ⟨x, hx, he⟩ := shiftedInverse_quasimode hA hn hs hε
  exact ⟨x, (shiftedInverse_unit hA hn).bump_nonzero hx he⟩

end Kirchhoff.Weights
