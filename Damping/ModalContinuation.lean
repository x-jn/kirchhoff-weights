module

public import Damping.ModalBasic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The continuation bound at all frequencies

The one-sided increment argument gives the variation bound for nonnegative
damping, without dividing by the frequency.
-/

noncomputable section
open Set

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x v : ℝ → E} {c y y' : ℝ → ℝ} {a b μ ω γ : ℝ}

/-- A continuation estimate with the control function of the Osgood argument. -/
theorem energy_by_variation
    (hab : a ≤ b) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hy : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hypos : ∀ t ∈ Ico a b, 0 ≤ y' t)
    (hcy : ∀ t ∈ Icc a b, ∀ s ∈ Icc t b, c s - c t ≤ y s - y t)
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t) :
    energy (c b) (x b) (v b) ≤ energy (c a) (x a) (v a) *
      Real.exp ((y b - y a) / μ) := by
  rw [sub_div]
  apply growth_of_upper_support (p := fun s => y s / μ) (p' := fun s => y' s / μ)
    hab (continuousOn_energy hc hx hv) (hy.div_const μ)
    (fun t ht => (hy' t ht).div_const μ)
  intro t ht
  let C := fun s => c t + (y s - y t)
  have hCt : C t = c t := by simp [C]
  have hCd : HasDerivWithinAt C (y' t) (Ici t) t :=
    ((hy' t ht).sub_const (y t)).const_add (c t)
  obtain ⟨hxt, hvt⟩ := hode t ht
  rw [← hCt] at hvt
  have hderiv := hasDerivWithinAt_energy hCd hxt hvt
  refine ⟨fun s => energy (C s) (x s) (v s), _, ?_, ?_, hderiv, ?_⟩
  · simp [hCt]
  · intro s hs
    have hcst : c s ≤ C s := by
      unfold C
      linarith only [hcy t (Ico_subset_Icc_self ht) s hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))
  · calc
      _ ≤ y' t * ‖x t‖ ^ 2 := sub_le_self _ (by positivity)
      _ = y' t / μ * (μ * ‖x t‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (energy_ge (hcμ t (Ico_subset_Icc_self ht)) _ _)
        (div_nonneg (hypos t ht) hμ.le)

end Damping.Modal
