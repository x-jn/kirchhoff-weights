module

public import Damping.ModalBasic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Coercivity and dissipation at one frequency

The same quadratic inequality controls the derivative of the modified energy
and the primitive of the full dissipation, including its displacement term.
Here `q` denotes the damping-to-frequency ratio and `G` bounds that ratio.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Damping.Modal

variable {μ c G κ γ q u : ℝ}

/-- The constants needed in the proof of the one-frequency bound. -/
theorem exists_kappa (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * G ≤ Real.sqrt μ / 2 ∧
      κ * (3 + 4 * G ^ 2 / μ) ≤ 4 := by
  let κ := min 1 (min (Real.sqrt μ / 2 / (G + 1)) (4 / (3 + 4 * G ^ 2 / μ)))
  have hκ : 0 < κ := by unfold κ; positivity
  have hsmall : κ ≤ Real.sqrt μ / 2 / (G + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨κ, hκ, min_le_left _ _, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ.le)
      ((le_div_iff₀ (by positivity : 0 < G + 1)).mp hsmall)
  · apply (le_div_iff₀ (by positivity : 0 < 3 + 4 * G ^ 2 / μ)).mp
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- The linear growth bound supplies a uniform ratio bound at high frequency. -/
theorem ratio_bound {ω : ℝ} (hω : 1 ≤ ω) (hG : 0 ≤ G)
    (hγ : γ ≤ G * (1 + ω)) : γ / ω ≤ 2 * G := by
  rw [div_le_iff₀ (by linarith : 0 < ω)]
  linarith only [hγ, mul_le_mul_of_nonneg_left hω hG]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy with a cross term, with the ratio given separately. -/
def modified (κ q c : ℝ) (x v : E) : ℝ := energy c x v + 2 * κ * (q * ⟪x, v⟫)

/-- The derivative of the cross term in `eq:xv` for `q = γ / ω`. -/
def crossSlope (γ q c : ℝ) (x v : E) : ℝ :=
  γ * ‖v‖ ^ 2 - γ * c * ‖x‖ ^ 2 - 2 * γ * q * ⟪x, v⟫

theorem cross_bound (hμ : 0 < μ) (hc : μ ≤ c) (x v : E) :
    2 * Real.sqrt μ * |⟪x, v⟫| ≤ energy c x v := by
  have hsq := sq_nonneg (Real.sqrt μ * ‖x‖ - ‖v‖)
  rw [sub_sq, mul_pow, Real.sq_sqrt hμ.le] at hsq
  have habs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
    (by positivity : 0 ≤ 2 * Real.sqrt μ)
  unfold energy
  linarith only [hsq, habs, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)]

theorem modified_bounds (hμ : 0 < μ) (hc : μ ≤ c) (hκ : 0 ≤ κ)
    (hsmall : κ * G ≤ Real.sqrt μ / 2) (hq : 0 ≤ q) (hqG : q ≤ G) (x v : E) :
    energy c x v / 2 ≤ modified κ q c x v ∧
      modified κ q c x v ≤ 3 / 2 * energy c x v := by
  have hkq := (mul_le_mul_of_nonneg_left hqG hκ).trans hsmall
  have habs : |2 * κ * (q * ⟪x, v⟫)| ≤ energy c x v / 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * κ by positivity),
      abs_mul, abs_of_nonneg hq]
    linarith only [mul_le_mul_of_nonneg_right hkq (abs_nonneg ⟪x, v⟫),
      cross_bound hμ hc x v]
  unfold modified
  exact ⟨by linarith only [(abs_le.mp habs).1], by linarith only [(abs_le.mp habs).2]⟩

theorem young_cross (hμ : 0 < μ) (hc : μ ≤ c) (hG : 0 ≤ G) (x v : E) :
    4 * G * |⟪x, v⟫| ≤ c * ‖x‖ ^ 2 + 4 * G ^ 2 / μ * ‖v‖ ^ 2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
    (by positivity : 0 ≤ 4 * G))
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith only [sq_nonneg (μ * ‖x‖ - 2 * G * ‖v‖),
    mul_le_mul_of_nonneg_right hc (mul_nonneg hμ.le (sq_nonneg ‖x‖))]

/-- Both terms of the energy are dissipated modulo a total derivative. -/
theorem full_dissipation_le (hμ : 0 < μ) (hc : μ ≤ c)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hqG : q ≤ G) (x v : E) :
    γ * energy c x v ≤ (3 + 4 * G ^ 2 / μ) * (γ * ‖v‖ ^ 2) -
      2 * crossSlope γ q c x v := by
  have hcross : -(4 * q * ⟪x, v⟫) ≤ c * ‖x‖ ^ 2 + 4 * G ^ 2 / μ * ‖v‖ ^ 2 := by
    apply le_trans _ (young_cross hμ hc (hq.trans hqG) x v)
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs ⟪x, v⟫) hq,
      mul_le_mul_of_nonneg_right hqG (abs_nonneg ⟪x, v⟫)]
  unfold energy crossSlope
  linarith only [mul_le_mul_of_nonneg_left hcross hγ]

/-- Differential estimate for an upper supporting coefficient with slope `u`. -/
theorem modified_slope_le (hμ : 0 < μ) (hc : μ ≤ c) (hκ : 0 ≤ κ)
    (hsmall : κ * G ≤ Real.sqrt μ / 2) (hdamp : κ * (3 + 4 * G ^ 2 / μ) ≤ 4)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hqG : q ≤ G) (hu : 0 ≤ u) (x v : E) :
    u * ‖x‖ ^ 2 - 4 * γ * ‖v‖ ^ 2 + 2 * κ * crossSlope γ q c x v ≤
      (2 / μ * u - 2 * κ / 3 * γ) * modified κ q c x v := by
  obtain ⟨hlo, hhi⟩ := modified_bounds hμ hc hκ hsmall hq hqG x v
  have hcoe : u * ‖x‖ ^ 2 ≤ 2 / μ * u * modified κ q c x v := by
    calc
      _ = 2 / μ * u * (μ * ‖x‖ ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlo, energy_ge hc x v])
        (by positivity)
  have hvel : 0 ≤ γ * ‖v‖ ^ 2 := by positivity
  linarith only [hcoe, mul_le_mul_of_nonneg_left hhi (mul_nonneg hκ hγ),
    mul_le_mul_of_nonneg_left (full_dissipation_le hμ hc hγ hq hqG x v) hκ,
    mul_le_mul_of_nonneg_right hdamp hvel]

end Damping.Modal
