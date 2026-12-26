module

public import Damping.ModalBounds

@[expose] public section

/-!
# The single-frequency exponential estimate

Replacing the coefficient at s by c(t)+y(s)-y(t) gives a differentiable
upper support touching the modified energy at t. This implements the
integrating-factor argument even when m is only locally Lipschitz.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x v : ℝ → E} {c y y' : ℝ → ℝ} {a b μ G ω γ κ t : ℝ}

/-- Equation `eq:xv`. The statement only requires nonzero frequency. -/
theorem hasDerivWithinAt_cross_scaled (hω : ω ≠ 0)
    (hx : HasDerivWithinAt x (ω • v t) (Ici t) t)
    (hv : HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t) :
    HasDerivWithinAt (fun s => γ / ω * ⟪x s, v s⟫)
      (crossSlope γ (γ / ω) (c t) (x t) (v t)) (Ici t) t := by
  convert (hasDerivWithinAt_cross hx hv).const_mul (γ / ω) using 1
  unfold crossSlope
  field_simp

theorem continuousOn_modified (κ q : ℝ)
    (hc : ContinuousOn c (Icc a b)) (hx : ContinuousOn x (Icc a b))
    (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun s => modified κ q (c s) (x s) (v s)) (Icc a b) :=
  (continuousOn_energy hc hx hv).add
    (continuousOn_const.mul (continuousOn_const.mul (hx.inner hv)))

variable (hab : a ≤ b) (hμ : 0 < μ) (hω : 0 < ω) (hγ : 0 ≤ γ) (hG : γ / ω ≤ G)
    (hκ : 0 ≤ κ) (hsmall : κ * G ≤ Real.sqrt μ / 2)
    (hdamp : κ * (3 + 4 * G ^ 2 / μ) ≤ 4)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hypos : ∀ t ∈ Ico a b, 0 ≤ y' t)
    (hcy : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b, c s - c t ≤ y s - y t)
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t)

include hab hμ hω hγ hG hκ hsmall hdamp hc hcμ hy hy' hypos hcy hx hv hode

/-- Comparison for the modified energy with no derivative of c in the hypotheses. -/
theorem modified_growth :
    modified κ (γ / ω) (c b) (x b) (v b) ≤ modified κ (γ / ω) (c a) (x a) (v a) *
      Real.exp (2 / μ * (y b - y a) - 2 * κ / 3 * γ * (b - a)) := by
  let p := fun s => 2 / μ * y s - 2 * κ / 3 * γ * s
  let p' := fun s => 2 / μ * y' s - 2 * κ / 3 * γ
  have hp : ContinuousOn p (Icc a b) :=
    (continuousOn_const.mul hy).sub (continuousOn_const.mul continuousOn_id)
  have hp' : ∀ t ∈ Ico a b, HasDerivWithinAt p (p' t) (Ici t) t := by
    intro t ht
    simpa [p, p'] using! ((hy' t ht).const_mul (2 / μ)).sub
      ((hasDerivWithinAt_id t (Ici t)).const_mul (2 * κ / 3 * γ))
  have hdiff : 2 / μ * (y b - y a) - 2 * κ / 3 * γ * (b - a) = p b - p a := by
    unfold p
    ring
  rw [hdiff]
  apply growth_of_upper_support hab (continuousOn_modified κ (γ / ω) hc hx hv) hp hp'
  intro t ht
  let C := fun s => c t + (y s - y t)
  have hCt : C t = c t := by simp [C]
  have hCd : HasDerivWithinAt C (y' t) (Ici t) t :=
    ((hy' t ht).sub_const (y t)).const_add (c t)
  obtain ⟨hxt, hvt⟩ := hode t ht
  have hcross := (hasDerivWithinAt_cross_scaled hω.ne' hxt hvt).const_mul (2 * κ)
  rw [← hCt] at hvt
  have hderiv := hasDerivWithinAt_energy hCd hxt hvt
  refine ⟨fun s => modified κ (γ / ω) (C s) (x s) (v s), _, ?_, ?_, hderiv.add hcross, ?_⟩
  · simp [hCt]
  · intro s hs
    have hcst : c s ≤ C s := by
      unfold C
      linarith only [hcy t (Ico_subset_Icc_self ht) s hs]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))) le_rfl
  · exact modified_slope_le hμ (hcμ t (Ico_subset_Icc_self ht)) hκ hsmall hdamp hγ
      (div_nonneg hγ hω.le) hG (hypos t ht) (x t) (v t)

/-- Equation `eq:onefreq` on any compact interval with a positive frequency. -/
theorem one_frequency :
    energy (c b) (x b) (v b) ≤ 3 * energy (c a) (x a) (v a) *
      Real.exp (2 / μ * (y b - y a) - 2 * κ / 3 * γ * (b - a)) := by
  have hmod := modified_growth hab hμ hω hγ hG hκ hsmall hdamp hc hcμ
    hy hy' hypos hcy hx hv hode
  have hq := div_nonneg hγ hω.le
  have hinit := (modified_bounds hμ (hcμ a (left_mem_Icc.mpr hab)) hκ hsmall hq hG
    (x a) (v a)).2
  have hend := (modified_bounds hμ (hcμ b (right_mem_Icc.mpr hab)) hκ hsmall hq hG
    (x b) (v b)).1
  have hexp := Real.exp_pos (2 / μ * (y b - y a) - 2 * κ / 3 * γ * (b - a))
  linarith only [hend, hmod, mul_le_mul_of_nonneg_right hinit hexp.le]

end Damping.Modal
