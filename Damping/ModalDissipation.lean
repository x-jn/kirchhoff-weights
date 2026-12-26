module

public import Damping.ModalFrequency
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Full time-integrated dissipation for a single frequency

No time derivative of the coefficient is used here. The two boundary
terms are bounded by modal energies at the ends of the interval.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Damping.Modal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x v : ℝ → E} {c : ℝ → ℝ} {a b μ G ω γ : ℝ}

theorem scaled_cross_le {q d : ℝ} (hμ : 0 < μ) (hd : μ ≤ d)
    (hq : 0 ≤ q) (hqG : q ≤ G) (x v : E) :
    2 * |q * ⟪x, v⟫| ≤ G / Real.sqrt μ * energy d x v := by
  have hG := hq.trans hqG
  rw [abs_mul, abs_of_nonneg hq]
  calc
    _ ≤ 2 * G * |⟪x, v⟫| := by
      linarith only [mul_le_mul_of_nonneg_right hqG (abs_nonneg ⟪x, v⟫)]
    _ = G / Real.sqrt μ * (2 * Real.sqrt μ * |⟪x, v⟫|) := by
      have hs := Real.sqrt_pos.mpr hμ
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (cross_bound hμ hd x v) (by positivity)

variable (hab : a ≤ b) (hμ : 0 < μ) (hω : 0 < ω) (hγ : 0 ≤ γ) (hG : γ / ω ≤ G)
    (hc : ContinuousOn c (Icc a b)) (hcμ : ∀ t ∈ Icc a b, μ ≤ c t)
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hode : ∀ t ∈ Ico a b, HasDerivWithinAt x (ω • v t) (Ici t) t ∧
      HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t)

include hab hμ hω hγ hG hc hcμ hx hv hode

/-- A finite interval bound independent of its length. -/
theorem integral_full_dissipation :
    (∫ t in a..b, γ * energy (c t) (x t) (v t)) ≤
      (3 + 4 * G ^ 2 / μ) * (∫ t in a..b, γ * ‖v t‖ ^ 2) +
      G / Real.sqrt μ * (energy (c a) (x a) (v a) + energy (c b) (x b) (v b)) := by
  let q := γ / ω
  let R := 3 + 4 * G ^ 2 / μ
  let X := fun t => q * ⟪x t, v t⟫
  let X' := fun t => crossSlope γ q (c t) (x t) (v t)
  have hq := div_nonneg hγ hω.le
  have hX : ContinuousOn X (Icc a b) := continuousOn_const.mul (hx.inner hv)
  have hX' : ContinuousOn X' (Icc a b) := by
    unfold X' crossSlope
    exact ((continuousOn_const.mul (hv.norm.pow 2)).sub
      ((continuousOn_const.mul hc).mul (hx.norm.pow 2))).sub
        (continuousOn_const.mul (hx.inner hv))
  have hXd : ∀ t ∈ Ioo a b, HasDerivWithinAt X (X' t) (Ioi t) t := by
    intro t ht
    obtain ⟨hxt, hvt⟩ := hode t ⟨ht.1.le, ht.2⟩
    exact (hasDerivWithinAt_cross_scaled hω.ne' hxt hvt).Ioi_of_Ici
  have hXint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hX hXd
    (hX'.intervalIntegrable_of_Icc hab)
  have hY : IntervalIntegrable (fun t => γ * energy (c t) (x t) (v t)) volume a b :=
    (continuousOn_const.mul (continuousOn_energy hc hx hv)).intervalIntegrable_of_Icc hab
  have hZ : IntervalIntegrable (fun t => R * (γ * ‖v t‖ ^ 2)) volume a b :=
    (continuousOn_const.mul (continuousOn_const.mul (hv.norm.pow 2))).intervalIntegrable_of_Icc hab
  have hW : IntervalIntegrable (fun t => 2 * X' t) volume a b :=
    (continuousOn_const.mul hX').intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab hY (hZ.sub hW)
    (fun t ht => full_dissipation_le hμ (hcμ t ht) hγ hq hG (x t) (v t))
  rw [intervalIntegral.integral_sub hZ hW, intervalIntegral.integral_const_mul R,
    intervalIntegral.integral_const_mul (2 : ℝ), hXint] at hmono
  have ha : 2 * |X a| ≤ G / Real.sqrt μ * energy (c a) (x a) (v a) :=
    scaled_cross_le hμ (hcμ a (left_mem_Icc.mpr hab)) hq hG (x a) (v a)
  have hb : 2 * |X b| ≤ G / Real.sqrt μ * energy (c b) (x b) (v b) :=
    scaled_cross_le hμ (hcμ b (right_mem_Icc.mpr hab)) hq hG (x b) (v b)
  unfold R at hmono
  linarith only [hmono, ha, hb, le_abs_self (X a), neg_le_abs (X b)]

end Damping.Modal
