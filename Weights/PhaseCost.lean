module

public import Weights.PhaseStable

@[expose] public section

/-!
# Absorbing the far transfer costs

The comparison of two outer transports costs the square of the
transport bound. In the past that square is absorbed in the expansion
already accumulated on the preceding long stay. In the future it is
absorbed in the reciprocal of the cutoff.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Finset

variable {T U : ℕ → Op} {g h w W S : ℕ → ℝ} {e : Plane} {s t m l : ℕ}
    {A B c C D E F K r ω α μ L : ℝ}

theorem displacement_factors
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hE : 1 ≤ E) (hD : 0 < D) (hDE : r^2 ≤ E*D)
    (hω : 1 ≤ ω) (hK : 0 ≤ K)
    (h₁ : A*K ≤ ω) (h₂ : A^2*F*B ≤ ω) :
    K ≤ ω^2*E ∧
    A*r * (K * D⁻¹) ≤ ω^2*E ∧
    ((A*r)^2 * (F*ω)) * (B*D⁻¹) ≤ ω^2*E := by
  have ha := zero_le_one.trans hA
  have hx := zero_le_one.trans hr
  have hw := zero_le_one.trans hω
  have hω' : ω ≤ ω^2 := by rw [pow_two]; exact le_mul_of_one_le_right hw hω
  have hr' : r ≤ r^2 := by rw [pow_two]; exact le_mul_of_one_le_right hx hr
  have hu : r^2 * D⁻¹ ≤ E := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hD).mpr hDE
  have hu' := (mul_le_mul_of_nonneg_right hr' (inv_pos.mpr hD).le).trans hu
  refine ⟨(le_mul_of_one_le_left hK hA).trans
    ((h₁.trans hω').trans (le_mul_of_one_le_right (sq_nonneg _) hE)),?_,?_⟩
  · rw [show A*r*(K*D⁻¹) = A*K*(r*D⁻¹) by ring]
    exact mul_le_mul (h₁.trans hω') hu' (by positivity) (sq_nonneg _)
  · rw [show (A*r)^2*(F*ω)*(B*D⁻¹) = (A^2*F*B*ω)*(r^2*D⁻¹) by ring]
    have hh := mul_le_mul_of_nonneg_right h₂ hw
    rw [← pow_two] at hh
    exact mul_le_mul hh hu (by positivity) (sq_nonneg _)

theorem past_expansion (hμ : 0 ≤ μ) (hα : α/64 ≤ μ/2) (hL : 0 ≤ L) :
    Real.exp (α/64*L)^2 ≤ 1 * Real.exp (2*μ*L) := by
  rw [pow_two,← Real.exp_add,one_mul,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hα hL,mul_nonneg hμ hL]

theorem future_allowance (hα : 0 ≤ α) (hS : 0 ≤ S l) :
    1 ≤ (cutoff α S l)⁻¹ ∧
    Real.exp (α/16*S l)^2 ≤ (cutoff α S l)⁻¹ * 1 := by
  rw [cutoff,← Real.exp_neg,mul_one,pow_two,← Real.exp_add,Real.exp_le_exp,Real.one_le_exp_iff]
  constructor <;> linarith [mul_nonneg hα hS]

theorem displacementCost_nonneg (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C) :
    0 ≤ displacementCost B c C := by
  have := lineCost_pos hB hc
  unfold displacementCost
  positivity

/-- The physical coefficient ω² in the past estimate. The second
large-scale inequality absorbs both inverse products in the exterior. -/
theorem past_stability_scaled (he : ‖e‖ = 1) (hst : s ≤ t)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hb' : ScaledBound (shift U s) h (t-s) B)
    (hp : Pull (shift T s) g (t-s) e c) (hq : Pull (shift U s) h (t-s) e c)
    (hw : ∀ j, 0 ≤ w j) (hC : 0 ≤ C)
    (hband : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j)
    (hfar : ∀ j < s, ‖T j - U j‖ ≤ F * ω * w j)
    (hA : 1 ≤ A) (hα₀ : 0 ≤ α) (hμ : 0 ≤ μ) (hα : α/64 ≤ μ/2) (hL : 0 ≤ L)
    (hT : ProductBound T 0 s (A * Real.exp (α/64*L)))
    (hU : ProductBound U 0 s (A * Real.exp (α/64*L)))
    (hD₁ : 0 < s → Real.exp (2*μ*L) ≤ divisor g 0 (t-s))
    (hD₂ : 0 < s → Real.exp (2*μ*L) ≤ divisor h 0 (t-s))
    (hω : 1 ≤ ω) (h₁ : A * displacementCost B c C ≤ ω) (h₂ : A^2*F*(B/c) ≤ ω)
    (j : ℕ) (hj : j ≤ t) :
    ‖pastValue T s t e j - pastValue U s t e j‖ ≤ ω^2 * ∑ k ∈ range t, w k := by
  obtain ⟨h₃,h₄,h₅⟩ := displacement_factors hA (Real.one_le_exp_iff.mpr (by positivity))
    le_rfl (Real.exp_pos _) (past_expansion hμ hα hL) hω
    (displacementCost_nonneg hB hc hC) h₁ h₂
  rw [mul_one] at h₃ h₄ h₅
  have := zero_le_one.trans hA
  exact past_stability he hst hg hh hB hc hb hb' hp hq hw hband hfar
    (by positivity) hT hU (Real.exp_pos _) hD₁ hD₂ (sq_nonneg _) h₃ h₄ h₅ j hj

/-- The future estimate uses ω² ε_l^(-1). An independent outer weight
W covers the time unit on a later edge. -/
theorem future_stability_scaled (he : ‖e‖ = 1) (hst : s ≤ t)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (reverseOp T t) g (t-s) B)
    (hb' : ScaledBound (reverseOp U t) h (t-s) B)
    (hp : Pull (reverseOp T t) g (t-s) e c) (hq : Pull (reverseOp U t) h (t-s) e c)
    (hw : ∀ j, 0 ≤ w j) (hW : ∀ j, 0 ≤ W j) (hC : 0 ≤ C)
    (hband : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * w j)
    (hfar : ∀ j, t ≤ j → j < m → ‖T j - U j‖ ≤ F * ω * W j)
    (hα : 0 ≤ α) (hS : 0 ≤ S l)
    (hT : ProductBound T t m (Real.exp (α/16*S l)))
    (hU : ProductBound U t m (Real.exp (α/16*S l)))
    (hω : 1 ≤ ω) (h₁ : displacementCost B c C ≤ ω) (h₂ : F*(B/c) ≤ ω)
    (j : ℕ) (hj : s ≤ j) (hm : j ≤ m) :
    ‖futureValue T s t e j - futureValue U s t e j‖ ≤
      ω^2 * (cutoff α S l)⁻¹ * ((∑ k ∈ Ico s t, w k) + ∑ k ∈ Ico s j, W k) := by
  obtain ⟨hE,hE'⟩ := future_allowance hα hS
  obtain ⟨h₃,h₄,h₅⟩ := displacement_factors (A := 1) le_rfl
    (Real.one_le_exp_iff.mpr (by positivity)) hE one_pos hE' hω
    (displacementCost_nonneg hB hc hC) (B := B/c) (F := F)
    (by simpa using h₁) (by simpa using h₂)
  simp only [one_mul,inv_one,mul_one] at h₄ h₅
  exact future_stability he hst hg hh hB hc hb hb' hp hq hw hW hband hfar
    (Real.exp_pos _).le hT hU (mul_nonneg (sq_nonneg _) (zero_le_one.trans hE))
      h₃ h₄ h₅ j hj hm

end Kirchhoff.Weights.Phase
