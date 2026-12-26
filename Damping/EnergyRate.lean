module

public import Damping.EnergyIntegrable
public import Damping.RegularityStrain

@[expose] public section

/-!
# First variation bounded by the frequency moment of the energy
-/

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}
  {L μ c : ℝ}

theorem integrable_omega_energy (h : Local.InDomain ν ω u v) (hω : ∀ y, 0 ≤ ω y)
    (hmω : Measurable ω) (c : ℝ) :
    Integrable (fun y => ω y * Modal.energy c (ω y • u y) (v y)) ν :=
  integrable_genergy h hmω hω hmω (G := 1)
    (fun y => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one) c

theorem strainRate_le (h : Local.InDomain ν ω u v) (hω : ∀ y, 0 ≤ ω y)
    (hmω : Measurable ω) (hμ : 0 < μ) (hc : μ ≤ c) (hL : 0 ≤ L) :
    L * |Local.strainRate ν ω u v| ≤
      L / Real.sqrt μ * (∫ y, ω y * Modal.energy c (ω y • u y) (v y) ∂ν) := by
  have hroot : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hrate := (Local.Regularity.integrable_rate h hω hmω).abs
  have hbound : Real.sqrt μ * |Local.strainRate ν ω u v| ≤
      ∫ y, ω y * Modal.energy c (ω y • u y) (v y) ∂ν := by
    unfold Local.strainRate
    apply le_trans (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hroot.le)
    rw [← integral_const_mul]
    apply integral_mono (hrate.const_mul _) (integrable_omega_energy h hω hmω c)
    intro y
    change Real.sqrt μ * |2 * ω y * ⟪ω y • u y, v y⟫| ≤ _
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hω y))]
    linarith only [mul_le_mul_of_nonneg_left
      (Modal.cross_bound hμ hc (ω y • u y) (v y)) (hω y)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hroot]
  linarith only [mul_le_mul_of_nonneg_left hbound hL]

end Damping.Energy
