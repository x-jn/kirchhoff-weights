module

public import Unified.InverseAngles
public import Weights.PhaseZeta
public import Weights.PhaseChange

@[expose] public section

/-!
# Old active boundaries on complete prepared bands

A change of every transfer by at most A times its chronological
weight produces an angle which, after multiplication by the radius
at the anchor, is as small as desired relative to the anchor weight.
The upper bound on the base scale is uniform over the entire prefix.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Finset Filter Cascade.Directions Weights.Phase

variable {a R α A B c η J : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K M W s t l : ℕ}
    {T V : ℕ → Op} {g h : ℕ → ℝ} {e : Plane}

structure AngleReady (a R α : ℝ) (U S H : ℕ → ℝ) (K W : ℕ) (A B c J η : ℝ) : Prop
    extends Ready a R α U S H K where
  past : displacementCost B c A * (count W * a^2) * total a R U H ≤ η
  complete : displacementCost B c A * (2 * a^(K+1) * count W) * total a R U H ≤ η
  recent : J * total a R U H ≤ η

theorem Family.angles {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (K W : ℕ) (A B c J : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, AngleReady a R α (𝒰 R) (𝒮 R) (ℋ R) K W A B c J η := by
  filter_upwards [h.ready hα K,
    h.angle_small (displacementCost B c A * (count W * a^2)) hη,
    h.angle_small (displacementCost B c A * (2 * a^(K+1) * count W)) hη,
    h.angle_small J hη] with R hr h₁ h₂ h₃
  exact ⟨hr,h₁,h₂,h₃⟩

namespace AngleReady

theorem introduction (hw : AngleReady a R α U S H K W A B c J η) (hp : Allowed S H W p)
    (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j)
    (hB : 0 < B) (hc : 0 < c) (hA : 0 ≤ A)
    (hb : ScaledBound (shift T s) g (t-s) B) (hb' : ScaledBound (shift V s) h (t-s) B)
    (hp₁ : Pull (shift T s) g (t-s) e c) (hp₂ : Pull (shift V s) h (t-s) e c)
    (hst : s ≤ t) (ht : t ≤ Damping.Waits.middle S H p (M+1))
    (herr : ∀ j, s ≤ j → j < t → ‖T j - V j‖ ≤ A * weight a R α U S H p K M j) :
    radius a R U S H p t * ‖pastValue T s t e t - pastValue V s t e t‖ ≤
      η * weight a R α U S H p K M t := by
  rw [past_inside hst,past_inside hst]
  have hd : 0 ≤ displacementCost B c A :=
    mul_nonneg (mul_nonneg (lineCost_pos hB hc).le (by norm_num)) hA
  have hsum := shift_change herr
  have hf : ∑ j ∈ Ico s t, weight a R α U S H p K M j ≤
      ∑ j ∈ range t, weight a R α U S H p K M j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      (fun _ _ _ => (hw.weight_pos ..).le)
  have hchange := prepared_lipschitz he hg hh hB hc hb hb' hp₁ hp₂
    (hsum.trans (mul_le_mul_of_nonneg_left hf hA)) le_rfl
  refine (mul_le_mul_of_nonneg_left hchange (hw.radius_pos _ _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hw.past_sum hp ht) hd).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw.past (hw.weight_pos ..).le

theorem old_removal (hw : AngleReady a R α U S H K W A B c J η) (hp : Allowed S H W p)
    (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j)
    (hB : 0 < B) (hc : 0 < c) (hA : 0 ≤ A)
    (hb : ScaledBound (reverseOp T t) g (t-s) B) (hb' : ScaledBound (reverseOp V t) h (t-s) B)
    (hp₁ : Pull (reverseOp T t) g (t-s) e c) (hp₂ : Pull (reverseOp V t) h (t-s) e c)
    (hst : s ≤ t) (hl : l+K+3 ≤ M/4) (hs : l ≤ nodeGen S H p s)
    (ht : t ≤ Damping.Waits.middle S H p (4*(l+K+1)))
    (herr : ∀ j, s ≤ j → j < t → ‖T j - V j‖ ≤ A * weight a R α U S H p K M j) :
    radius a R U S H p s * ‖futureValue T s t e s - futureValue V s t e s‖ ≤
      η * weight a R α U S H p K M s := by
  rw [future_inside hst,future_inside hst]
  have hd : 0 ≤ displacementCost B c A :=
    mul_nonneg (mul_nonneg (lineCost_pos hB hc).le (by norm_num)) hA
  have hchange := prepared_lipschitz he hg hh hB hc hb hb' hp₁ hp₂
    (reverse_change herr) le_rfl
  refine (mul_le_mul_of_nonneg_left hchange (hw.radius_pos _ _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hw.complete_sum hp hl hs ht) hd).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw.complete (hw.weight_pos ..).le


theorem recent_removal (hw : AngleReady a R α U S H K W A B c J η)
    {x : ℝ} (hJ : 0 ≤ J) (hx : x ≤ J * weight a R α U S H p K M s) :
    radius a R U S H p s * x ≤ η * weight a R α U S H p K M s :=
  (hw.recent_angle hJ hx).trans (mul_le_mul_of_nonneg_right hw.recent (hw.weight_pos ..).le)

end AngleReady
end Kirchhoff.Unified.Stage
