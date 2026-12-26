module

public import Kirchhoff.Gevrey.Shift
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Summing a capped cost by interpolation

The summable power of a profile controls the number of generations
with appreciable cost. The residual factor in the initial scale tends
to zero uniformly in the passive label.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real Filter
open scoped Topology

variable {a θ : ℝ} {L : Shift}

private theorem capped_power {x : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) (hθ' : θ < 1) :
    min 1 x ≤ x ^ θ := by
  rcases le_total 1 x with h | h
  · exact (min_le_left ..).trans (Real.one_le_rpow h hθ.le)
  apply (min_le_right ..).trans
  rcases hx.eq_or_lt with hx | hx
  · exact hx.symm.le.trans (by positivity)
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hx h hθ'.le

theorem profile_sqrt_identity (ha : 1 < a) (θ : ℝ) (l : ℕ) :
    (a^l)^θ * √((a ^ (2*(1-θ))) ^ l) = a^l := by
  have ha' := zero_lt_one.trans ha
  have hl : 0 < a^l := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha'.le, mul_comm (2*(1-θ)),
    Real.rpow_natCast_mul ha'.le, ← Real.rpow_mul hl.le, ← Real.rpow_add hl,
    show θ + 2 * (1 - θ) * (1/2) = 1 by ring, Real.rpow_one]

theorem profile_power_sum (hL : 0 < L.x) (hθ : 1 < L.p * θ) (s : Finset ℕ) :
    (∑ j ∈ s, profile L j ^ θ) = ∑ j ∈ s, profile ⟨L.x, L.p * θ, hθ⟩ j := by
  refine Finset.sum_congr rfl ?_
  intro j _
  exact (Real.rpow_mul (show 0 ≤ L.x / (L.x + j) by positivity) L.p θ).symm

theorem profile_cap_of_bounds (ha : 1 < a) (hL : 0 < L.x) (hθ : 0 < θ) (hθ' : θ < 1)
    {F S : ℝ} (hs : 0 ≤ S) (hF : ∀ l : ℕ, (a ^ l) ^ θ ≤ F * (a ^ l * profile L l))
    (hS : ∀ s : Finset ℕ, (∑ j ∈ s, profile L j ^ θ) ≤ S)
    (W : ℝ) (hw : 0 ≤ W) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ J : ℝ in atTop, ∀ l : ℕ, ∀ s : Finset ℕ,
      (∑ j ∈ s, min 1 (W * J^2 * a^l * profile L j)) ≤ δ * (J^2 * a^l * profile L l) := by
  have ha' := zero_lt_one.trans ha
  have hz : Tendsto (fun J : ℝ => W^θ * S * F * (J^2)^(-(1-θ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ')).comp
        (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul (W^θ * S * F)
  filter_upwards [hz.eventually_le_const hd, eventually_gt_atTop 0] with J hJ hj l s
  have hl := profile_pos hL l
  have hm : (J^2:ℝ)^(-(1-θ)) * J^2 = (J^2:ℝ)^θ := by
    rw [← Real.rpow_add_one (by positivity : (J:ℝ)^2 ≠ 0)]
    ring_nf
  calc
    _ ≤ ∑ j ∈ s, (W * J^2 * a^l)^θ * profile L j ^ θ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := profile_pos hL j
      rw [← Real.mul_rpow (by positivity) hp.le]
      exact capped_power (by positivity) hθ hθ'
    _ = (W * J^2 * a^l)^θ * ∑ j ∈ s, profile L j ^ θ := (Finset.mul_sum ..).symm
    _ ≤ (W * J^2 * a^l)^θ * S := mul_le_mul_of_nonneg_left (hS s) (by positivity)
    _ = W^θ * (J^2)^θ * S * (a^l)^θ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hw (by positivity)]
      ring
    _ ≤ W^θ * (J^2)^θ * S * (F * (a^l * profile L l)) :=
      mul_le_mul_of_nonneg_left (hF l) (by positivity)
    _ = W^θ * S * F * (J^2)^(-(1-θ)) * (J^2 * a^l * profile L l) := by
      rw [← hm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)

#print axioms profile_cap_of_bounds

end Kirchhoff.Gevrey.FarSum
