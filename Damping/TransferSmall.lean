module

public import Damping.TransferInitial
public import Unified.StageMoments

@[expose] public section

/-!
# Uniform fourth moment of a tame path

The multiplicity bound concerns a single generation. Neither the
ambient set nor the number of steps is bounded here.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits Kirchhoff.Unified
open Kirchhoff.Unified.Stage (Schedule Family)
open Finset Filter Real

variable {ι : Type*} [DecidableEq ι]
variable {a R α ε : ℝ} {U S H : ℕ → ℝ} {l : ι → ℕ}
variable {I A : Finset ι} {x v : ι → ℝ → ℝ}

/-- Only two labels in each generation. This works for a subfamily
and also when one or both pairs are zero. -/
theorem fourth_le (h : Schedule a R U S H)
    (hc : ∀ m, ((I.filter fun i => l i = m).card : ℝ) ≤ 2)
    (hs : ∀ i ∈ I \ A, x i 0 ^ 2 + v i 0 ^ 2 ≤ cutoff α S (l i)^2) :
    fourth a R l I A x v ≤ 2 * ∑ m ∈ (I \ A).image l, Stage.moment a R α S 4 2 m := by
  have hm : ∀ i ∈ I \ A, l i ∈ (I \ A).image l := fun _ hi => mem_image_of_mem _ hi
  calc
    _ ≤ ∑ i ∈ I \ A, Stage.moment a R α S 4 2 (l i) := by
      refine sum_le_sum fun i hi => ?_
      rw [Stage.moment, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (hs i hi) (by positivity)
    _ = ∑ m ∈ (I \ A).image l,
        ∑ _i ∈ ((I \ A).filter fun i => l i = m), Stage.moment a R α S 4 2 m :=
      (sum_fiberwise_of_maps_to' hm (Stage.moment a R α S 4 2)).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      rw [sum_const, nsmul_eq_mul]
      have hsub := filter_subset_filter (fun i => l i = m) (sdiff_subset (s := I) (t := A))
      have hh : (((I \ A).filter fun i => l i = m).card : ℝ) ≤
          ((I.filter fun i => l i = m).card : ℝ) := by exact_mod_cast card_le_card hsub
      exact mul_le_mul_of_nonneg_right (hh.trans (hc m)) (h.moment_nonneg _ _ _ _)

theorem eventually_fourth {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (I A : Finset ι) (l : ι → ℕ) (x v : ι → ℝ → ℝ),
      (∀ m, ((I.filter fun i => l i = m).card : ℝ) ≤ 2) →
      (∀ i ∈ I \ A, x i 0 ^ 2 + v i 0 ^ 2 ≤ cutoff α (𝒮 R) (l i)^2) →
      fourth a R l I A x v ≤ ε := by
  filter_upwards [h.schedules, h.small_moment hα 4 (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 2) hε] with R hR hM
  intro I A l x v hc hs
  exact (fourth_le hR hc hs).trans (hM _)

theorem initial_size {C T : ℝ} (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ C*ε ≤ 1 ∧
      boost C T * (Arcs.ceiling C * ε) ≤ 1 := by
  have hc := zero_lt_one.trans_le hC
  have ht := hc.trans_le (ceiling_ge hc.le)
  have hb : 0 < boost C T := by unfold boost; positivity
  let D := C + boost C T * Arcs.ceiling C
  have hd : 0 < D := by unfold D; positivity
  have hu : C ≤ D := le_add_of_nonneg_right (by positivity)
  have hv : boost C T * Arcs.ceiling C ≤ D := le_add_of_nonneg_left hc.le
  refine ⟨D⁻¹, by positivity, inv_le_one_of_one_le₀ (hC.trans hu), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hu (inv_pos.mpr hd).le).trans_eq (mul_inv_cancel₀ hd.ne')
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv (inv_pos.mpr hd).le).trans_eq (mul_inv_cancel₀ hd.ne')

end Damping.Transfer.Modal
