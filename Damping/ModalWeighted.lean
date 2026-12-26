module

public import Damping.ModalDecay
public import Damping.ModalVariation
public import Damping.DiniData

@[expose] public section

/-!
# Bounds for a moving exponential weight

At frequencies at least one we can keep the input weight and additionally
gain an exponential factor in damping times elapsed time. The identities
below also express the weighted energy as a sum of two squares.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {φ : ℝ → ℝ} {μ : ℝ}

omit [InnerProductSpace ℝ E] in
theorem weighted_at_mode {c c₀ M z y w r : ℝ} {x v x₀ v₀ : E}
    (hμ : 0 < μ) (hc : μ ≤ c) (hc₀ : 0 ≤ c₀) (hy : y ≤ M) (hw : 0 ≤ w)
    (hone : energy c x v ≤ 3 * energy c₀ x₀ v₀ * Real.exp (2 / μ * y - z)) :
    w * Real.exp (r + z) * (‖x‖ ^ 2 + ‖v‖ ^ 2) ≤
      prefactor μ c₀ M * (w * Real.exp r * (‖x₀‖ ^ 2 + ‖v₀‖ ^ 2)) := by
  have he := decay_of_one_frequency hμ hc hc₀ hy hone
  apply (mul_le_mul_of_nonneg_left he
    (show 0 ≤ w * Real.exp (r + z) by positivity)).trans
  rw [Real.exp_add]
  have hcancel : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = prefactor μ c₀ M * (w * Real.exp r * (‖x₀‖ ^ 2 + ‖v₀‖ ^ 2)) *
        (Real.exp z * Real.exp (-z)) := by ring
    _ ≤ _ := by rw [hcancel, mul_one]

theorem variation_le_endpoint {K : ℝ≥0} {T t : ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    variation K 0 r t ≤ variation K 0 r T := by
  have h₁ := (hr.abs.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have h₂ := (hr.abs.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) ht.2
  unfold variation
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _)) K.coe_nonneg

/-- The weighted moment in the spectral graph coordinates. -/
def weightedMoment (ω g : Y → ℝ) (φ : ℝ → ℝ) (k t : ℝ) (u v : Y → E) (y : Y) : ℝ :=
  ω y * Real.exp (φ (ω y) + k * g y * t) * (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)

/-- The multiplier for the two spectral coordinates. -/
def momentFactor (ω g : Y → ℝ) (φ : ℝ → ℝ) (k t : ℝ) (y : Y) : ℝ :=
  Real.sqrt (ω y * Real.exp (φ (ω y) + k * g y * t))

omit [MeasurableSpace Y] in
theorem moment_squares (u v : Y → E) (k t : ℝ) (y : Y) (hy : 0 ≤ ω y) :
    ‖momentFactor ω g φ k t y • (ω y • u y)‖ ^ 2 +
      ‖momentFactor ω g φ k t y • v y‖ ^ 2 = weightedMoment ω g φ k t u v y := by
  simp only [momentFactor, weightedMoment, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (mul_nonneg hy (Real.exp_pos _).le), mul_add]

theorem measurable_moment_weight (hω : Measurable ω) (hg : Measurable g)
    (hφ : MonotoneOn φ (Ici 1)) (k t : ℝ) :
    AEStronglyMeasurable (fun y => ω y * Real.exp (φ (ω y) + k * g y * t))
      (ν.restrict {y | 1 ≤ ω y}) := by
  have h₁ := Dini.weighted_factor_measurable (ν := ν) hω hφ
  have h₂ : Measurable (fun y => Real.exp (k * g y * t)) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hg).mul measurable_const)
  simp only [Real.exp_add, ← mul_assoc]
  exact h₁.mul h₂.aestronglyMeasurable

theorem measurable_moment {p q : Y → E}
    (hω : Measurable ω) (hg : Measurable g) (hφ : MonotoneOn φ (Ici 1))
    (hd : Local.InDomain ν ω p q) (k t : ℝ) :
    AEStronglyMeasurable (weightedMoment ω g φ k t p q) (ν.restrict {y | 1 ≤ ω y}) :=
  (measurable_moment_weight hω hg hφ k t).mul
    (Dini.measurable_pair hω hd).aestronglyMeasurable.restrict

end Damping.Modal
