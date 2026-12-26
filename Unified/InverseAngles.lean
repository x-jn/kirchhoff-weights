module

public import Unified.StageCalendar

@[expose] public section

/-!
# Error weights at old active endpoints

These estimates compare the radius at an anchor with the actual
chronological weights. The first two sums cover unchanged bands.
The third uses the bound for a common suffix of bands whose outer
ends need not match. The final old switch needs no sum.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Finset Filter

variable {a R α : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K M W s t l : ℕ}

namespace Ready

theorem past_sum (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hs : s ≤ middle S H p (M+1)) :
    radius a R U S H p s * ∑ u ∈ range s, weight a R α U S H p K M u ≤
      (count W * a^2 * total a R U H) * weight a R α U S H p K M s := by
  rw [mul_sum,mul_right_comm (count W)]
  refine le_trans (sum_le_sum ?_) (h.history hp hs)
  intro u hu
  exact mul_le_mul_of_nonneg_right (h.radius_anti p (mem_range.mp hu).le) (h.weight_pos ..).le

theorem complete_sum (h : Ready a R α U S H K) (hp : Allowed S H W p)
    (hl : l+K+3 ≤ M/4) (hs : l ≤ nodeGen S H p s)
    (ht : t ≤ middle S H p (4*(l+K+1))) :
    radius a R U S H p s * ∑ u ∈ Ico s t, weight a R α U S H p K M u ≤
      (2 * a^(K+1) * count W * total a R U H) * weight a R α U S H p K M s := by
  let w := weight a R α U S H p K M
  let r := radius a R U S H p
  have hr : 0 < a := h.apos
  have hw : 0 < w s := h.weight_pos ..
  calc
    _ ≤ ∑ u ∈ Ico s t, r u * (2 * a^(K+1) * w s) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro u hu
      obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
      have hg := nodeGen_mono S H p (hu₂.le.trans ht)
      rw [nodeGen_middle] at hg
      have hg' := nodeGen_mono S H p hu₁
      have h₁ : r s ≤ a^(K+1) * r u :=
        (h.err_shift hg').trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h.growth.le (by omega)) (h.radius_pos _ _).le)
      have h₂ : w u ≤ 2 * w s := (h.old hp hl (hu₂.le.trans ht)).trans
        (mul_le_mul_of_nonneg_left (h.delta_le ..) (by norm_num))
      exact (mul_le_mul h₁ h₂ (h.weight_pos ..).le
        (mul_nonneg (by positivity) (h.radius_pos _ _).le)).trans_eq (by ring)
    _ ≤ (count W * total a R U H) * (2 * a^(K+1) * w s) := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (h.sum_radius hp t)) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg
        (fun u hu => mem_range.mpr (mem_Ico.mp hu).2)
        (fun u _ _ => (h.radius_pos _ _).le)
    _ = _ := by unfold w; ring


theorem recent_angle (h : Ready a R α U S H K) {C x : ℝ}
    (hC : 0 ≤ C) (hx : x ≤ C * weight a R α U S H p K M s) :
    radius a R U S H p s * x ≤
      C * total a R U H * weight a R α U S H p K M s := by
  calc
    _ ≤ total a R U H * (C * weight a R α U S H p K M s) :=
      (mul_le_mul_of_nonneg_left hx (h.radius_pos p s).le).trans
        (mul_le_mul_of_nonneg_right (h.err_le _) (mul_nonneg hC (h.weight_pos ..).le))
    _ = _ := by ring

theorem last_angle (h : Ready a R α U S H K) {C x : ℝ}
    (hC : 0 ≤ C) (hx : x ≤ C) :
    radius a R U S H p (middle S H p M) * x ≤
      C * weight a R α U S H p K M (middle S H p M) := by
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hx (h.radius_pos p _).le |>.trans
    (mul_le_mul_of_nonneg_right
      (Damping.Extension.radius_le_weight (r := radius a R U S H p)
        le_rfl (delta_pos ..).le) hC)

end Ready

theorem Family.angle_small {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, C * total a R (𝒰 R) (ℋ R) ≤ η := by
  have ht := h.total_tendsto.const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hη)

end Kirchhoff.Unified.Stage
