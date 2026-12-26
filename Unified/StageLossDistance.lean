module

public import Unified.StageLossOld

@[expose] public section

/-!
# Section distance at a trial node

Only the passive moment with one frequency is charged. This estimate
also covers very high future insertions padded by zero in the model.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Cascade Finset Damping.Waits Real Filter

structure Moments (a R α L : ℝ) (S : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ L
  speed : ∀ F : Finset ℕ, ∑ l ∈ F, cutoff α S l ≤ 1
  scale : ∀ F : Finset ℕ, 4*L * ∑ l ∈ F, freq R a l * cutoff α S l ≤ 1

variable {a R α L r z E J : ℝ} {V S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem moments_ready (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hL : 0 ≤ L) :
    ∀ᶠ R : ℝ in atTop, Moments a R α L (𝒮 R) := by
  filter_upwards [h.small_moment hα 0 zero_lt_one zero_le_one zero_lt_one,
    h.small_moment hα 1 zero_lt_one (by positivity : 0 ≤ 4*L) zero_lt_one] with R hp hq
  exact ⟨hL, by simpa only [moment,pow_zero,one_mul,Real.rpow_one] using hp,
    by simpa only [moment,pow_one,Real.rpow_one] using hq⟩

namespace Old

variable (b : Old r)

structure Trial (a R α L z E J : ℝ) (S : ℕ → ℝ) : Prop where
  active : b.D ≤ J * z
  level : |energy (b.I ∪ b.A) b.β b.x b.v 0 -
    energy (b.I ∪ b.A) b.β b.y b.w 0| ≤ E * z
  scale : ∀ i ∈ b.I, b.L i ≤ L * freq R a i.1
  actual : ∀ i ∈ b.I, amp (b.x i 0) (b.v i 0) ≤ cutoff α S i.1
  model : ∀ i ∈ b.I, amp (b.y i 0) (b.w i 0) ≤ cutoff α S i.1
  variation : ∀ i ∈ b.I, deviation b.x b.v b.y b.w i ≤ √(cutoff α S i.1) * z

theorem distance_le (h : Schedule a R V S H) (hm : Moments a R α L S)
    (hz : 0 ≤ z) (hu : b.Trial a R α L z E J S) :
    distance b.I b.L b.x b.v b.y b.w ≤ z := by
  have hn (l) := mul_nonneg (freq_pos h.rpos h.apos l).le (cutoff_pos α S l).le
  have hL := hm.nonneg
  have h₁ (i : Label) (hi : i ∈ b.I) :
      b.L i * Damping.Arcs.envelope b.x b.v b.y b.w i * deviation b.x b.v b.y b.w i ≤
        (2*L*z) * (freq R a i.1 * cutoff α S i.1) := by
    have he : cutoff α S i.1 ≤ 1 := by simpa using hm.speed {i.1}
    have hs : √(cutoff α S i.1) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one,by simpa using he⟩
    have hd := (hu.variation i hi).trans (mul_le_of_le_one_left hz hs)
    have hl := b.scales.nonneg i (Finset.subset_union_left hi)
    have hp := mul_le_mul (hu.scale i hi) (add_le_add (hu.actual i hi) (hu.model i hi))
      (envelope_nonneg b.x b.v b.y b.w i) (hl.trans (hu.scale i hi))
    exact (mul_le_mul hp hd (deviation_nonneg _ _ _ _ _)
      ((mul_nonneg hl (envelope_nonneg _ _ _ _ _)).trans hp)).trans_eq (by ring)
  refine (sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  have hh := sum_labels _ hn (fun i (hi : i ∈ b.I) => mem_image_of_mem Prod.fst hi)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*L*z)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hm.scale (b.I.image Prod.fst)) hz]

theorem delta_le (h : Schedule a R V S H) (hm : Moments a R α L S)
    (hz : 0 ≤ z) (hu : b.Trial a R α L z E J S) :
    b.δ ≤ (J+E+1)*z := by
  refine (add_le_add (add_le_add hu.active hu.level) (b.distance_le h hm hz hu)).trans_eq ?_
  ring

end Old
end Kirchhoff.Unified.Stage.Loss
