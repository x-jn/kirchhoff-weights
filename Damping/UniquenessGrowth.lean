module

public import Damping.ModalGrowth

@[expose] public section

/-!
# The primitive of the squared coefficient error

The forcing produced by the difference of two Kirchhoff coefficients is
controlled by a multiple of the derivative of a common increasing function.
We add its unused increment to the energy. The comparison uses one-sided
upper supports and hence applies to Lipschitz coefficients.
-/

noncomputable section
open Set
open scoped RealInnerProductSpace NNReal

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b μ ω γ A : ℝ} {K : ℝ≥0} {c F D : ℝ → ℝ} {x v f : ℝ → E}

/-- The source term in the energy estimate is integrated exactly. -/
theorem energy_growth_primitive (hab : a ≤ b) (hμ : 0 < μ)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hc : LipschitzOnWith K c (Icc a b))
    (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t + f t) (Ici t) t)
    (hcF : ContinuousOn F (Icc a b)) (hmF : MonotoneOn F (Icc a b))
    (hdF : ∀ t ∈ Ico a b, HasDerivWithinAt F (D t) (Ici t) t)
    (hf : ∀ t ∈ Ico a b, ‖f t‖ ^ 2 ≤ A * D t) :
    energy (c b) (x b) (v b) ≤ (energy (c a) (x a) (v a) + (F b - F a) * A) *
      Real.exp (((K : ℝ) / μ + 1) * (b - a)) := by
  let p := fun t : ℝ => ((K : ℝ) / μ + 1) * t
  let H := fun t => energy (c t) (x t) (v t) + (F b - F t) * A
  have hH : ContinuousOn H (Icc a b) := (continuousOn_energy hc.continuousOn hx hv).add
    ((continuousOn_const.sub hcF).mul continuousOn_const)
  have hp : ContinuousOn p (Icc a b) := continuousOn_const.mul continuousOn_id
  have hp' : ∀ t ∈ Ico a b, HasDerivWithinAt p ((K : ℝ) / μ + 1) (Ici t) t := by
    intro t _
    simpa [p] using (hasDerivWithinAt_id t (Ici t)).const_mul ((K : ℝ) / μ + 1)
  have hh : H b ≤ H a * Real.exp (p b - p a) := by
    apply growth_of_upper_support (p' := fun _ => (K : ℝ) / μ + 1) hab hH hp hp'
    intro t ht
    have htc := Ico_subset_Icc_self ht
    let C := fun s => c t + K * (s - t)
    have hCt : C t = c t := by simp [C]
    have hCd : HasDerivWithinAt C (K : ℝ) (Ici t) t := by
      simpa [C] using
        (((hasDerivWithinAt_id t (Ici t)).sub_const t).const_mul (K : ℝ)).const_add (c t)
    obtain ⟨hxt, hvt⟩ := hode t ht
    rw [← hCt] at hvt
    have hder := hasDerivWithinAt_energy_forced hCd hxt hvt
    have herr := ((hdF t ht).const_sub (F b)).mul_const A
    refine ⟨fun s => energy (C s) (x s) (v s) + (F b - F s) * A, _, ?_, ?_,
      hder.add herr, ?_⟩
    · simp [H, hCt]
    · intro s hs
      have hcst : c s ≤ C s := by
        unfold C
        linarith only [increment_le_of_lipschitzOnWith hc t htc s hs]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcst (sq_nonneg _))) le_rfl
    · have hkx : (K : ℝ) * ‖x t‖ ^ 2 ≤ K / μ * energy (c t) (x t) (v t) := by
        calc
          _ = K / μ * (μ * ‖x t‖ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hμ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (energy_ge (hcμ t htc) (x t) (v t))
            (div_nonneg K.2 hμ.le)
      have hforce : 2 * ⟪v t, f t⟫ ≤ energy (c t) (x t) (v t) + A * D t := by
        unfold energy
        have hi := le_trans (le_abs_self _) (abs_real_inner_le_norm (v t) (f t))
        linarith only [hi, sq_nonneg (‖v t‖ - ‖f t‖), hf t ht,
          mul_nonneg (hμ.le.trans (hcμ t htc)) (sq_nonneg ‖x t‖)]
      have hvel : 0 ≤ 4 * γ * ‖v t‖ ^ 2 := by positivity
      have hF : 0 ≤ F b - F t := sub_nonneg.mpr (hmF htc (right_mem_Icc.mpr hab) htc.2)
      have hmargin : 0 ≤ (K / μ + 1) * ((F b - F t) * A) := by positivity
      dsimp only [H]
      linarith only [hkx, hvel, hmargin, hforce]
  simpa [H, p, ← mul_sub] using hh

end Damping.Modal
