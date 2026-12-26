module

public import Unified.StageNorm
public import Unified.StageVariation

@[expose] public section

/-!
# A common cutoff for all passive comparisons

The fourth root suffices to compare a recent label with the model
using magnitude bounds alone. Older labels use the third frequency
moment and the two discrepancy sums in StageVariation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Filter Real

variable {a R α ε E J B C δ : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K W M l s : ℕ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem cutoff_le_one (h : Schedule a R V S H) (hα : 0 < α) (l : ℕ) :
    cutoff α S l ≤ 1 := by
  rw [cutoff,exp_le_one_iff]
  linarith only [mul_nonneg hα.le (zero_le_one.trans (h.Sle l))]

theorem Family.passive_small (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hE : 0 ≤ E)
    (hJ : 0 ≤ J) (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ l, Passive.Small (freq R a l) (cutoff α (𝒮 R) l) E J B C := by
  have hB0 := zero_le_one.trans hB
  have hs := h.absorb hα 0 one_pos (show 0 ≤ 2*E*B by positivity) one_pos
  have hΔ := h.absorb hα 3 one_pos (show 0 ≤ 2*E*C + 4*J*B by positivity) one_pos
  filter_upwards [h.schedules,hs,hΔ] with R t h₀ h₁
  intro l
  exact ⟨t.scale.trans (le_freq t.rpos.le t.growth.le l),cutoff_pos ..,
    cutoff_le_one t hα l,hE,hJ,hB,hC,by simpa only [pow_zero,one_mul,Real.rpow_one] using h₀ l,
    by simpa only [Real.rpow_one] using h₁ l⟩

theorem Family.recent_small (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop, ∀ l, 2 * cutoff α (𝒮 R) l ^ ((1:ℝ)/4) ≤ 1 := by
  simpa only [pow_zero,one_mul] using
    h.absorb hα 0 (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)≤2) one_pos

theorem Family.append_small (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ l, a * (2+C) * (freq R a l * cutoff α (𝒮 R) l) ≤ 1 := by
  have ha := zero_lt_one.trans h.growth
  simpa only [pow_one,Real.rpow_one] using
    h.absorb hα 1 one_pos (show 0 ≤ a * (2+C) by positivity) one_pos

theorem self_le_quarter_mul (hε : 0 < ε)
    (hsmall : 2*ε^((1:ℝ)/4) ≤ 1) (hδ : ε^((1:ℝ)/4) ≤ δ) :
    2*ε ≤ √ε*δ := by
  have hq : ε^((1:ℝ)/4) * ε^((1:ℝ)/4) = √ε := by
    rw [← Real.rpow_add hε,sqrt_eq_rpow,show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
  have h1 : 2*√ε ≤ δ := by
    rw [← hq,← mul_assoc]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hε.le _) hsmall).trans hδ
  exact le_trans (by rw [mul_left_comm,mul_self_sqrt hε.le])
    (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg ε))

theorem Ready.recent_change {X : Type*} [SeminormedAddCommGroup X] {x y : X}
    (h : Ready a R α V S H K) (hsmall : 2*cutoff α S l^((1:ℝ)/4) ≤ 1)
    (hl : M/4 ≤ l+K+2) (hx : ‖x‖ ≤ cutoff α S l) (hy : ‖y‖ ≤ cutoff α S l)
    (p : ℕ → ℕ) (s : ℕ) :
    ‖x-y‖ ≤ √(cutoff α S l)*weight a R α V S H p K M s := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (self_le_quarter_mul (cutoff_pos ..) hsmall
      ((h.recent h.alpha hl).trans (h.delta_le ..))))

theorem Ready.old_endpoint (h : Ready a R α V S H K)
    (hp : Allowed S H W p) (hl : l+K+3 ≤ M/4)
    (hs : s ≤ middle S H p (4*(l+K+1))) (t : ℕ) :
    weight a R α V S H p K M s ≤ 2 * weight a R α V S H p K M t :=
  (h.old hp hl hs).trans (mul_le_mul_of_nonneg_left (h.delta_le ..) (by norm_num))

end Kirchhoff.Unified.Stage
