module

public import Damping.ModalBounds

@[expose] public section

/-!
# Conversion from the scalar control to exponential decay

The constants below are uniform over the spectral parameter. The negative
exponential is retained exactly, rather than bounded by a frequency-independent
decay factor.
-/

noncomputable section

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E]
    {μ c c₀ y M z : ℝ} {x v x₀ v₀ : E}

/-- Lower coercivity with a constant depending only on the positive floor. -/
theorem norm_sq_le_energy (hμ : 0 < μ) (hc : μ ≤ c) (x v : E) :
    ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ (1 + 1 / μ) * energy c x v := by
  have hx : ‖x‖ ^ 2 ≤ 1 / μ * energy c x v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ, mul_comm]
    exact energy_ge hc x v
  have hv : ‖v‖ ^ 2 ≤ energy c x v :=
    le_add_of_nonneg_right (mul_nonneg (hμ.le.trans hc) (sq_nonneg _))
  linarith only [hx, hv]

/-- Upper coercivity at the initial coefficient. -/
theorem energy_le_norm_sq (hc : 0 ≤ c) (x v : E) :
    energy c x v ≤ (1 + c) * (‖x‖ ^ 2 + ‖v‖ ^ 2) := by
  unfold energy
  linarith only [sq_nonneg ‖x‖, mul_nonneg hc (sq_nonneg ‖v‖)]

/-- The uniform prefactor in the conclusion of the decay theorem. -/
def prefactor (μ c₀ M : ℝ) : ℝ :=
  (1 + 1 / μ) * 3 * (1 + c₀) * Real.exp (2 / μ * M)

theorem prefactor_pos (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (M : ℝ) :
    0 < prefactor μ c₀ M := by
  unfold prefactor
  positivity

/-- Bounded coefficient variation makes the prefactor time-independent. -/
theorem decay_of_one_frequency (hμ : 0 < μ) (hc : μ ≤ c) (hc₀ : 0 ≤ c₀)
    (hy : y ≤ M)
    (hone : energy c x v ≤ 3 * energy c₀ x₀ v₀ * Real.exp (2 / μ * y - z)) :
    ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤
      prefactor μ c₀ M * Real.exp (-z) * (‖x₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
  have he := energy_le_norm_sq hc₀ x₀ v₀
  have hexp : Real.exp (2 / μ * y - z) ≤ Real.exp (2 / μ * M - z) :=
    Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hy (by positivity)) le_rfl)
  calc
    _ ≤ (1 + 1 / μ) * energy c x v := norm_sq_le_energy hμ hc x v
    _ ≤ (1 + 1 / μ) * (3 * ((1 + c₀) * (‖x₀‖ ^ 2 + ‖v₀‖ ^ 2)) *
          Real.exp (2 / μ * M - z)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hone.trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
        hexp (Real.exp_pos _).le (by positivity))
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      unfold prefactor
      ring

end Damping.Modal
