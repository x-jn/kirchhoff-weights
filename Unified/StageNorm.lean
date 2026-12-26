module

public import Unified.StagePhysical

@[expose] public section

/-!
# Endpoint amplitudes and both passive norms

The active coordinates carry the maximum norm and the transfer
coordinates carry the Euclidean norm. All estimates on the propagated
pairs are retained in the Euclidean norm until the last projection.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Real
open scoped RealInnerProductSpace InnerProduct

variable {v : Plane} {y y' : Pair} {T U : ℕ → Op} {A A' : Op} {d d' : ℕ → ℝ} {b s : ℕ}

theorem amplitude_le (hv : ‖v‖ = 1) (y : Pair) : |amplitude v y| ≤ 2 * ‖y‖ := by
  unfold amplitude
  refine (abs_real_inner_le_norm v _).trans ?_
  rw [hv, one_mul]
  exact asPair_symm_bound y

theorem amplitude_sub_le (hv : ‖v‖ = 1) (y y' : Pair) :
    |amplitude v y - amplitude v y'| ≤ 2 * ‖y-y'‖ := by
  simpa only [amplitude,map_sub,inner_sub_right] using amplitude_le hv (y-y')

theorem update_norm_le (hv : ‖v‖ = 1) {Y Z : ℝ} (hy : ‖y‖ ≤ Y)
    (hz : ‖zeta T d b A v s‖ ≤ Z) : ‖update T d b A v y s‖ ≤ 2 * Y * Z := by
  rw [update,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ((amplitude_le hv y).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
    hz (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hy))

theorem update_sub_le (hv : ‖v‖ = 1) {Y Z X D : ℝ}
    (hy : ‖y‖ ≤ Y) (hΔ : ‖y-y'‖ ≤ X) (hz : ‖zeta U d' b A' v s‖ ≤ Z)
    (hd : ‖zeta T d b A v s - zeta U d' b A' v s‖ ≤ D) :
    ‖update T d b A v y s - update U d' b A' v y' s‖ ≤ 2*Y*D + 2*X*Z := by
  unfold update
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (amplitude v y • zeta U d' b A' v s) _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul ((amplitude_le hv y).trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hd
      (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hy)))
    (mul_le_mul ((amplitude_sub_le hv y y').trans (mul_le_mul_of_nonneg_left hΔ (by norm_num)))
      hz (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hΔ)))

/-- E bounds the external coordinate, J its normalized correction,
B bounds the normalized solution in the past, and C measures the
accumulated difference before insertion of the frequency factors. -/
structure Small (f ε E J B C : ℝ) : Prop where
  freq : 1 ≤ f
  pos : 0 < ε
  upper : ε ≤ 1
  ext : 0 ≤ E
  step : 0 ≤ J
  band : 1 ≤ B
  cost : 0 ≤ C
  size : (2*E*B)*ε ≤ 1
  variation : (2*E*C + 4*J*B) * (f^3 * ε) ≤ 1

variable {f ε E J B C w : ℝ}

theorem self_le_sqrt (h : 0 < ε) (h' : ε ≤ 1) : ε ≤ √ε := by
  rw [Real.le_sqrt h.le h.le, sq]
  exact mul_le_of_le_one_right h.le h'

namespace Small

theorem past_size (h : Small f ε E J B C) (hv : ‖v‖ = 1)
    (hy : ‖y‖ ≤ E * ε^2) (hz : ‖zeta T d b A v s‖ ≤ B) :
    ‖update T d b A v y s‖ ≤ ε := by
  refine (update_norm_le hv hy hz).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.size h.pos.le]

theorem future_size (h : Small f ε E J B C) (hv : ‖v‖ = 1)
    (hy : ‖y‖ ≤ E * ε^4) (hz : ‖zeta T d b A v s‖ ≤ (√ε)⁻¹) :
    ‖update T d b A v y s‖ ≤ ε := by
  have hb := (hz.trans (inv_anti₀ h.pos (self_le_sqrt h.pos h.upper))).trans
    (le_mul_of_one_le_left (inv_pos.mpr h.pos).le h.band)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.pos.le h.upper (by decide : (3:ℕ) ≤ 4)) h.ext)
  refine (update_norm_le hv hy' hb).trans ?_
  have he := h.pos
  rw [show 2*(E*ε^3)*(B*ε⁻¹) = (2*E*B*ε)*ε by field_simp]
  exact mul_le_of_le_one_left he.le h.size

theorem past_change (h : Small f ε E J B C) (hv : ‖v‖ = 1) (hw : 0 ≤ w)
    (hy : ‖y‖ ≤ E * ε^2) (hΔ : ‖y-y'‖ ≤ 2*J*ε^2*w)
    (hz : ‖zeta U d' b A' v s‖ ≤ B)
    (hd : ‖zeta T d b A v s - zeta U d' b A' v s‖ ≤ f^2 * (C*f*w)) :
    ‖update T d b A v y s - update U d' b A' v y' s‖ ≤ √ε*w := by
  have he := h.pos
  have hJ := h.step
  have hB := zero_le_one.trans h.band
  have ha := le_mul_of_one_le_right (show 0 ≤ 2*(2*J*ε^2*w)*B by positivity)
    (show 1 ≤ f^3 from one_le_pow₀ h.freq)
  refine (update_sub_le hv hy hΔ hz hd).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (self_le_sqrt he h.upper) hw)
  linarith only [ha,mul_le_mul_of_nonneg_right h.variation (mul_nonneg he.le hw)]

theorem future_change (h : Small f ε E J B C) (hv : ‖v‖ = 1) (hw : 0 ≤ w)
    (hy : ‖y‖ ≤ E * ε^4) (hΔ : ‖y-y'‖ ≤ 2*J*ε^4*w)
    (hz : ‖zeta U d' b A' v s‖ ≤ (√ε)⁻¹)
    (hd : ‖zeta T d b A v s - zeta U d' b A' v s‖ ≤ f^2 * ε⁻¹ * (C*f*w)) :
    ‖update T d b A v y s - update U d' b A' v y' s‖ ≤ ε^2*w := by
  have he := h.pos
  have hJ := h.step
  have hB := zero_le_one.trans h.band
  have hb := (hz.trans (inv_anti₀ he (self_le_sqrt he h.upper))).trans
    (le_mul_of_one_le_left (inv_pos.mpr he).le h.band)
  have ha := le_mul_of_one_le_right (show 0 ≤ 2*(2*J*ε^3*w)*B by positivity)
    (show 1 ≤ f^3 from one_le_pow₀ h.freq)
  refine (update_sub_le hv hy hΔ hb hd).trans ?_
  rw [show 2*(E*ε^4)*(f^2*ε⁻¹*(C*f*w)) = 2*(E*ε^3)*(f^2*(C*f*w)) by field_simp,
      show 2*(2*J*ε^4*w)*(B*ε⁻¹) = 2*(2*J*ε^3*w)*B by field_simp]
  linarith only [ha,mul_le_mul_of_nonneg_right h.variation (mul_nonneg (sq_nonneg ε) hw)]

end Small
end Kirchhoff.Unified.Stage.Passive
