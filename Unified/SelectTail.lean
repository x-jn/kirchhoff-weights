module

public import Unified.SelectAngle
public import Weights.PhaseScale

@[expose] public section

/-!
# Geometric return tails and variation of the moving period

All estimates allow the proposed count to vary. The observation begins
at the centre of the mark, while the return arrays in the half-stay
calculation are ordered by depth from the cut.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Products Weights.Phase
open Gevrey.MovingProduct Gevrey.MovingSpectrum Filter Finset
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {A P : ι → ℕ → Op} {B q : ℝ}

theorem geometric_part {A P : ℕ → Op} {n : ℕ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (ht : ∀ j < n, ‖A j - P j‖ ≤ B * q^j) (D : ℕ) :
    ∑ j ∈ range (n-D), ‖A (D+j) - P (D+j)‖ ≤ B / (1-q) * q^D := by
  let E := fun j => if j < n then A j - P j else (0 : Op)
  have h : ∀ j, ‖E j - 0‖ ≤ B * q^j := by
    intro j
    rw [sub_zero]
    by_cases hj : j < n
    · rw [show E j = A j - P j from ite_eq_left hj]
      exact ht j hj
    · rw [show E j = 0 from ite_eq_right hj,norm_zero]
      positivity
  refine le_trans (le_of_eq ?_) (geometric_total hB hq hu h D (n-D))
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [sub_zero,show E (D+j) = A (D+j) - P (D+j) from ite_eq_left (by omega)]

theorem geometric_tail (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (ht : ∀ᶠ x in l, ∀ j < n x, ‖A x j - P x j‖ ≤ B * q^j) :
    Tail l n A P := by
  have hs := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).comp
    (deep_fst l)).const_mul (B / (1-q))
  rw [mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _) ?_
  filter_upwards [(deep_snd l).eventually ht] with z hz
  exact geometric_part hB hq hu hz _

theorem variation_reverse (P : ℕ → Op) (n : ℕ) :
    variation (reverseOp P n) 0 n = variation P 0 n := by
  simp only [variation,zero_add]
  rw [← sum_range_reflect (fun j => ‖P j - P (j+1)‖) (n-1)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [reverseOp,reverseOp,norm_adjugate_sub,mirror,mirror,norm_sub_rev,
    show n-(j+1+1) = n-1-1-j by omega,show n-(j+1) = n-1-1-j+1 by omega]

theorem variation_part (A P : ℕ → Op) (D n : ℕ) :
    variation A D (n-D) ≤ 2 * (∑ j ∈ range (n-D), ‖A (D+j) - P (D+j)‖)
      + variation P 0 n := by
  have hp : variation P D (n-D) ≤ variation P 0 n := by
    by_cases hd : D < n
    · exact subsum (e := fun j => ‖P j - P (j+1)‖)
        (fun _ => norm_nonneg _) (Nat.zero_le _) (by omega)
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact (show variation P D 0 = 0 by simp [variation]).le.trans
        (sum_nonneg fun _ _ => norm_nonneg _)
  have he := variation_le (fun j => A j - P j) 0 D (n-D)
  simp only [sub_zero] at he
  refine le_trans ?_ (add_le_add he hp)
  rw [variation,variation,variation,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h (k : ℕ) :
      A k - A (k+1) = ((A k - P k) - (A (k+1) - P (k+1))) + (P k - P (k+1)) := by abel
  rw [h]
  exact norm_add_le ..

theorem Tail.variation_limit (ht : Tail l n A P)
    (hp : Tendsto (fun x => variation (P x) 0 (n x)) l (𝓝 0)) :
    Tendsto (fun z : ℕ × ι => variation (A z.2) z.1 (n z.2 - z.1))
      (deep l) (𝓝 0) := by
  have hs := (Tendsto.const_mul 2 ht).add (hp.comp (deep_snd l))
  rw [mul_zero,zero_add] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _) (fun _ => variation_part ..)

/-- The adjugate preserves the period angle. Reversing the depth array
therefore gives the chronological prefix sum exactly. -/
theorem chronological (P : ℕ → Op) (n : ℕ) (hd : ∀ j < n, (P j).det = 1) :
    (∑ j ∈ range n, Elliptic.angle (reverseOp P n j)) =
      ∑ j ∈ range n, Elliptic.angle (P j) := by
  rw [← sum_range_reflect (fun j => Elliptic.angle (P j)) n]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [reverseOp,mirror,angle_adj (hd _ (by omega)),show n-(j+1) = n-1-j by omega]

end Kirchhoff.Unified.Select
