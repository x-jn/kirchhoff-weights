module

public import Unified.PacketArcMoments

@[expose] public section

/-!
# Displacement of the two external quadratic terms

We retain the full correction at every old label. A changed central
coordinate is multiplied by its own correction. This permits a separate
estimate of the omitted velocity at the last middle.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Finset MeasureTheory
open scoped Classical

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
    [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : Finset ι} {s t κ : ι → ℝ} {f g : ∀ j, C(Ω j, ℝ)}
    {R T S w : ℝ}

theorem adjustment_change
    (hR : 0 < R) (hT : 0 ≤ T) (hS : 0 ≤ S) (hw : 0 ≤ w)
    (ht : ∀ j, |t j| ≤ S)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hg : ∀ j, ‖g j‖ ≤ κ j) (hκ : ∀ j, κ j ≤ 1)
    (ha : ∀ j, ‖f j‖ * |s j - t j| ≤ κ j * (T*w))
    (hp : ∀ j ∉ A, |s j| ≤ κ j ∧ |t j| ≤ κ j ∧ |s j - t j| ≤ w)
    (hm : R * ∑ j, κ j ≤ 1) (hd : R * ∑ j, ‖f j - g j‖ ≤ w) :
    R * |adjustment ν A s f - adjustment ν A t g| ≤ (4+2*T+2*S)*w := by
  have hn (j : ι) : 0 ≤ κ j := (norm_nonneg _).trans (hf j)
  let F := fun j => moment (ν j) (s j) (f j) - s j ^ 2
  let G := fun j => moment (ν j) (t j) (g j) - t j ^ 2
  have hcorr : |∑ j, F j - ∑ j, G j| ≤
      2 * (∑ j, κ j) * (T*w) + (2*S+2) * ∑ j, ‖f j - g j‖ := by
    rw [← sum_sub_distrib,mul_sum,sum_mul,mul_sum,← sum_add_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro j _
    refine (moment_correction (ν j) (s j) (t j) (f j) (g j)).trans
      (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    · rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha j) zero_le_two
    linarith only [ht j,(hf j).trans (hκ j),(hg j).trans (hκ j)]
  have hpass : |∑ j ∈ Aᶜ, s j^2 - ∑ j ∈ Aᶜ, t j^2| ≤ 2 * (∑ j, κ j) * w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ)
        (fun j _ _ => hn j)) zero_le_two) hw)
    rw [← sum_sub_distrib,mul_sum,sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro j hj
    obtain ⟨hs,hu,hv⟩ := hp _ (mem_compl.mp hj)
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans ((add_le_add hs hu).trans_eq (two_mul _).symm))
      hv (abs_nonneg _) (mul_nonneg zero_le_two (hn j))
  rw [adjustment_eq,adjustment_eq,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add hcorr hpass)) hR.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg hT hw),
    mul_le_mul_of_nonneg_right hm hw,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 2*S+2 by positivity)]

end Kirchhoff.Weights.Cluster
