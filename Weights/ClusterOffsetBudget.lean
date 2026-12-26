module

public import Weights.ClusterOffset
public import Weights.ClusterActive

@[expose] public section

/-!
# A dimension-independent bound for the stiffness offset

The mark error is linear in the sum of the prescribed tolerances.
The passive cost is quadratic in the already prescribed cutoffs.
There is no need to renormalize the probability measure at a mark.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Finset
open Damping.Arcs (factor factor_nonneg)
open scoped Classical

variable {H T K a b κ τ : ℝ}

theorem markError_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    0 ≤ markError H T 2 K 2 := by
  have hF := factor_nonneg hH T
  unfold markError peak spreadCost
  positivity

theorem markError_le (hH : 0 ≤ H) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hK : a ≤ K) (hb : 0 ≤ b) (hk : 0 ≤ κ)
    (hl : τ ≤ 1) (hτ : 0 ≤ τ) (h₁ : b ≤ 2*τ) (h₂ : κ ≤ 2*τ) :
    markError H T b a κ ≤ markError H T 2 K 2 * τ := by
  have hf := factor_nonneg hH T
  have hh := ha.trans hK
  have hp : peak H T a κ ≤ peak H T K 2 :=
    mul_le_mul_of_nonneg_left (add_le_add hK (by linarith only [h₂,hl])) hf
  have hs : spreadCost H T b a κ ≤ spreadCost H T 2 K 2 * τ := by
    have hu := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right h₁ hH) h₁)
      (mul_le_mul_of_nonneg_left hK hf) (mul_nonneg hf ha) (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add h₂
      (mul_le_mul_of_nonneg_right hu hT)) hf).trans_eq (by unfold spreadCost; ring)
  unfold markError
  rw [mul_assoc _ (spreadCost H T 2 K 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp zero_le_two) hs
    (by unfold spreadCost; positivity) (by unfold peak; positivity)

theorem radius_small (r : ℝ) : radius r ≤ 2 * tolerance r := by
  unfold radius tolerance
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])) zero_le_two

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
  {z : ι → Pair} {g : Packets σ r}

theorem assemble_bound (z : ι → Pair) (g : Packets σ r) (j : ι) :
    ‖assemble z g j‖ ≤ ‖z j‖ + ‖g j‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q => ?_
  rw [assemble_apply]
  exact (norm_add_le ..).trans (add_le_add le_rfl ((g j).norm_coe_le_norm q))

theorem oscillation_bound (z : ι → Pair) (g : Packets σ r) (j : ι) :
    ‖oscillation (assemble z g) j‖ ≤ 2*‖g j‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q => ?_
  change ‖assemble z g j q - assemble z g j (centre σ r j)‖ ≤ _
  rw [assemble_apply,assemble_apply,add_sub_add_left_eq_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((g j).norm_coe_le_norm q)
    ((g j).norm_coe_le_norm _))

variable [Fintype ι] {A : Finset ι} {ε : ι → ℝ} {ρ : ℝ}

theorem offsetCost_le (hH : 0 ≤ H) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (ht : |ρ| ≤ 1) (hg : g ∈ Candidate.Tube σ r)
    (ha : ∀ j ∈ A, ‖central (assemble z g) j‖ ≤ K)
    (hp : ∀ j ∉ A, ‖z j‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) :
    offsetCost A H T (fun j => radius (r j) * |ρ|) (assemble z g) ≤
      markError H T 2 K 2 * (∑ j, tolerance (r j)) +
      4 * factor H T ^ 2 * (∑ j ∈ Aᶜ, ε j ^ 2) := by
  have hf := factor_nonneg hH T
  unfold offsetCost
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun j _ _ => (tolerance_pos (r j)).le)) (markError_nonneg hH hT hK))
    rw [mul_sum]
    refine sum_le_sum fun j hj => markError_le hH hT (norm_nonneg _) (ha j hj)
      (mul_nonneg (radius_pos _).le (abs_nonneg _)) (norm_nonneg _)
      (tolerance_le_one _) (tolerance_pos _).le ?_ ?_
    · exact (mul_le_of_le_one_right (radius_pos _).le ht).trans (radius_small _)
    exact (oscillation_bound z g j).trans (mul_le_mul_of_nonneg_left (hg j) zero_le_two)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hu := (assemble_bound z g j).trans
    (add_le_add (hp j (mem_compl.mp hj)) ((hg j).trans (he j)))
  exact (pow_le_pow_left₀ (mul_nonneg hf (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hu hf) 2).trans_eq (by ring)

end Kirchhoff.Weights.Cluster
