module

public import Weights.PhaseCost

@[expose] public section

/-!
# Reserving room for the physical scalar

The reference frequency is denoted by f. Apply the reduced comparison
with half this frequency, doubling the coefficient in its far estimate.
The remaining margin pays for the change of duration, as well as the
bounded backward multiplier in the band.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Weights.Phase Real Filter

def pastCap (A B c : ℝ) := max 2 A * (B/c)

structure Scale (A B c C f : ℝ) : Prop where
  product : 1 ≤ A
  band : 0 < B
  expansion : 0 < c
  rate : 0 ≤ C
  large : 1 ≤ f/2
  first : A * displacementCost B c C ≤ f/2
  second : A^2 * (2*C) * (B/c) ≤ f/2
  duration : max 1 (pastCap A B c) * C ≤ f/2

variable {A B c C f P N D z x μ α h σ : ℝ}

theorem scale_of_large (hA : 1 ≤ A) (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ f ≥ R, Scale A B c C f := by
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (2*A*displacementCost B c C),
    eventually_ge_atTop (2*A^2*(2*C)*(B/c)), eventually_ge_atTop (2*max 1 (pastCap A B c)*C)]
    with R hr h1 h2 h3
  intro f hf
  exact ⟨hA,hB,hc,hC,by linarith only [hr,hf],by linarith only [h1,hf],
    by linarith only [h2,hf],by linarith only [h3,hf]⟩

namespace Scale

theorem pos (p : Scale A B c C f) : 0 < f := by linarith only [p.large]

theorem first_future (p : Scale A B c C f) : displacementCost B c C ≤ f/2 :=
  (le_mul_of_one_le_left (displacementCost_nonneg p.band p.expansion p.rate) p.product).trans
    p.first

theorem second_future (p : Scale A B c C f) : 2*C*(B/c) ≤ f/2 := by
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) p.rate) (one_le_pow₀ p.product))
    (div_nonneg p.band.le p.expansion.le)).trans p.second

theorem past_budget (p : Scale A B c C f) :
    f^2/2 + pastCap A B c * (C*f) ≤ f^2 := by
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_max_right ..) p.rate).trans p.duration) p.pos.le
  linarith only [h]

theorem future_budget (p : Scale A B c C f) (hx : 1 ≤ x) :
    (f/2)^2 * x + √x * (C*f) ≤ f^2 * x := by
  have hC : C ≤ f/2 :=
    (le_mul_of_one_le_left p.rate (le_max_left ..)).trans p.duration
  have hroot : √x ≤ x := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one.trans hx,le_self_pow₀ hx (by decide)⟩
  have h := mul_le_mul hroot (mul_le_mul_of_nonneg_right hC p.pos.le)
    (mul_nonneg p.rate p.pos.le) (zero_le_one.trans hx)
  linarith only [h, mul_nonneg (sq_nonneg f) (zero_le_one.trans hx)]

theorem near (p : Scale A B c C f) (hN : N ≤ 2) :
    N * displacementCost B c C ≤ f^2 / 2 := by
  have h := mul_le_mul hN p.first_future (displacementCost_nonneg p.band p.expansion p.rate)
    (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h, mul_le_mul_of_nonneg_left p.large p.pos.le]

theorem far (p : Scale A B c C f) (hN : 0 < N) (hP : 1 ≤ P)
    (hD : 0 < D) (hpay : P^2*N ≤ D) :
    N * (A*P * (displacementCost B c C * D⁻¹)) ≤ f^2/2 ∧
    N * ((A*P)^2 * (C*f) * (B/c * D⁻¹)) ≤ f^2/2 ∧
    N * (A*P * (B/c * D⁻¹)) ≤ pastCap A B c := by
  have hd : P^2 ≤ 1 * (D/N) := by rw [one_mul]; exact (le_div_iff₀ hN).mpr hpay
  obtain ⟨_,h1,h2⟩ := displacement_factors p.product hP le_rfl (div_pos hD hN) hd p.large
    (displacementCost_nonneg p.band p.expansion p.rate) p.first p.second
  rw [mul_one, inv_div, div_eq_mul_inv N D] at h1 h2
  have hp : P*N ≤ D :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hP (by decide : (2:ℕ) ≠ 0)) hN.le).trans hpay
  have h3 := (div_le_one hD).mpr hp
  rw [div_eq_mul_inv] at h3
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (zero_le_one.trans p.product) (div_nonneg p.band.le p.expansion.le))
  have h5 := mul_le_mul_of_nonneg_right (le_max_right (2:ℝ) A)
    (div_nonneg p.band.le p.expansion.le)
  unfold pastCap
  exact ⟨by linarith only [h1,sq_nonneg f], by linarith only [h2,sq_nonneg f],
    by linarith only [h4,h5]⟩

end Scale

/-- The short wait at introduction is at most twice the preceding
long wait. This allows the full inverse scalar and two exterior products. -/
theorem past_reserve (hμ : 0 < μ) (hα : α = μ/4) (hh : 0 ≤ h) (hσ : σ ≤ 2*h) :
    exp (α/64*h)^2 * exp (α/64*σ) ≤ exp (2*μ*h) := by
  rw [sq,← exp_add,← exp_add,exp_le_exp,hα]
  linarith only [mul_nonneg hμ.le hh,mul_le_mul_of_nonneg_left hσ hμ.le]

theorem past_far_reserve (hμ : 0 < μ) (hα : α = μ/4) (hh : 0 ≤ h) (hσ : σ ≤ 2*h)
    (hconst : A*(B/c) ≤ exp (μ/2*h)) :
    exp (α/64*σ) * (A * exp (α/64*h) * (B/c * (exp (2*μ*h))⁻¹)) ≤ exp (-μ*h) := by
  rw [show exp (α/64*σ) * (A * exp (α/64*h) * (B/c * (exp (2*μ*h))⁻¹)) =
      A*(B/c)*(exp (α/64*σ)*exp (α/64*h)*(exp (2*μ*h))⁻¹) by ring]
  refine (mul_le_mul_of_nonneg_right hconst (by positivity)).trans ?_
  rw [← exp_neg,← exp_add,← exp_add,← exp_add,exp_le_exp,hα]
  linarith only [mul_nonneg hμ.le hh,mul_le_mul_of_nonneg_left hσ hμ.le]

end Kirchhoff.Unified.Stage.Passive
