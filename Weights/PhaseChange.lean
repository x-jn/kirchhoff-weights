module

public import Weights.PhaseScale

@[expose] public section

/-!
# Linear dependence of the normalized solutions on the path

The comparison uses the chronological displacement in both directions.
The two paths may have different products of hyperbolic multipliers.
A common lower bound D on the two remaining products suffices.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Cascade.Products Finset

variable {T U : ℕ → Op} {g h w : ℕ → ℝ} {e : Plane} {N k s t : ℕ}
    {B c C D ξ : ℝ}

theorem shift_change (he : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j) :
    ∑ j ∈ range (t-s), ‖shift T s j - shift U s j‖ ≤ C * ∑ j ∈ Ico s t, w j := by
  rw [sum_Ico_eq_sum_range,mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have := mem_range.mp hj
  exact he (s+j) (by omega) (by omega)

theorem reverse_change (he : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j) :
    ∑ j ∈ range (t-s), ‖reverseOp T t j - reverseOp U t j‖ ≤ C * ∑ j ∈ Ico s t, w j := by
  rw [sum_Ico_eq_sum_range,← sum_range_reflect (fun j => w (s+j)) (t-s),mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have := mem_range.mp hj
  rw [reverseOp,reverseOp,norm_adjugate_sub,mirror,mirror,
    show s+(t-s-1-j) = t-(j+1) by omega]
  exact he _ (by omega) (by omega)

def displacementCost (B c C : ℝ) := lineCost B c * 2 * C

theorem prepared_displacement (he : ‖e‖ = 1)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hb' : ScaledBound U h N B)
    (hp : Pull T g N e c) (hq : Pull U h N e c)
    (hs : ∑ j ∈ range N, ‖T j - U j‖ ≤ C * ξ) (hk : k ≤ N)
    (hD : 0 < D) (hD₁ : D ≤ divisor g k (N-k)) (hD₂ : D ≤ divisor h k (N-k)) :
    ‖prepared T N e k - prepared U N e k‖ ≤ displacementCost B c C * D⁻¹ * ξ := by
  have h₁ := add_le_add (inv_anti₀ hD hD₁) (inv_anti₀ hD hD₂)
  have h₂ : 0 ≤ C * ξ := (sum_nonneg fun _ _ => norm_nonneg _).trans hs
  refine (prepared_change he hg hh hB hc hb hb' hp hq hs hk).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (lineCost_pos hB hc).le) h₂).trans_eq ?_
  rw [displacementCost]
  ring

theorem prepared_lipschitz (he : ‖e‖ = 1)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hb' : ScaledBound U h N B)
    (hp : Pull T g N e c) (hq : Pull U h N e c)
    (hs : ∑ j ∈ range N, ‖T j - U j‖ ≤ C * ξ) (hk : k ≤ N) :
    ‖prepared T N e k - prepared U N e k‖ ≤ displacementCost B c C * ξ := by
  simpa only [inv_one,mul_one] using prepared_displacement he hg hh hB hc hb hb'
    hp hq hs hk one_pos (divisor_prefix hg).1 (divisor_prefix hh).1

theorem prepared_initial (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hp : Pull T g N e c)
    (hD : 0 < D) (hD₁ : D ≤ divisor g 0 N) :
    ‖prepared T N e 0‖ ≤ B/c * D⁻¹ := by
  have hx := prepared_bound hg hc hb hp (Nat.zero_le _)
  rw [Nat.sub_zero] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hD hD₁) (by positivity))

/-- Continue beyond the outer end, allowing an independent budget ψ
for the displacement of the transfers outside the band. -/
theorem transported_change {x y : Plane} {P Q : Op} {A ψ K L : ℝ}
    (hξ : 0 ≤ ξ) (hψ : 0 ≤ ψ)
    (hP : ‖P‖ ≤ A) (hPQ : ‖P-Q‖ ≤ (A^2*C)*ψ)
    (hx : ‖x-y‖ ≤ K*D⁻¹*ξ) (hy : ‖y‖ ≤ B*D⁻¹)
    (h₁ : A*(K*D⁻¹) ≤ L) (h₂ : (A^2*C)*(B*D⁻¹) ≤ L) :
    ‖P x - Q y‖ ≤ L * (ξ+ψ) := by
  have hX := (P.le_opNorm (x-y)).trans
    (mul_le_mul hP hx (norm_nonneg _) ((norm_nonneg _).trans hP))
  have hY := ((P-Q).le_opNorm y).trans
    (mul_le_mul hPQ hy (norm_nonneg _) ((norm_nonneg _).trans hPQ))
  rw [map_sub,← mul_assoc] at hX
  change ‖P y - Q y‖ ≤ _ at hY
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P y) _).trans (add_le_add
    (hX.trans (mul_le_mul_of_nonneg_right h₁ hξ)) (hY.trans ?_))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h₂ hψ

theorem ProductBound.interval {i j : ℕ} (h : ProductBound T s t B) (hi : s ≤ i) (hj : j ≤ t) :
    ProductBound T i j B :=
  fun x y hx hy => h x y (hi.trans hx) (hy.trans hj)

theorem sum_interval_le {i j : ℕ} (hw : ∀ k, 0 ≤ w k) (hi : s ≤ i) (hj : j ≤ t) :
    ∑ k ∈ Ico i j, w k ≤ ∑ k ∈ Ico s t, w k := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_Ico.mpr ⟨hi.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2.trans_le hj⟩
  exact fun k _ _ => hw k

end Kirchhoff.Weights.Phase
