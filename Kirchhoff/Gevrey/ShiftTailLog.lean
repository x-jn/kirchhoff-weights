module

public import Kirchhoff.Gevrey.ShiftTail
public import Kirchhoff.Analysis.Rate

@[expose] public section

/-!
# Inverting the clock for spectral growth

For real powers above one the logarithm of the spectral moment grows
like the remaining time raised to the power -1/(p-1). The constants account
for the change of time unit by the square root of the baseline stiffness.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open scoped Topology

variable {L : Shift} {a c C t R T b p m M : ℝ} {j : ℕ}

/-- Comparison scale for the logarithm of a positive spectral moment. -/
def logClock (p T t : ℝ) := (1 / (T-t)) ^ (1 / (p-1) : ℝ)

theorem power_root (hL : 0 < L.x) (hc : 0 < c) (j : ℕ) :
    (1 / (c * powerTail L j)) ^ (1 / (L.p-1) : ℝ) = (1/c) ^ (1 / (L.p-1) : ℝ) * (L.x+j) := by
  have hx := powerTail_pos hL j
  apply Real.log_injOn_pos (by exact show 0 < _ by positivity)
    (by exact show 0 < _ by positivity)
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), one_div (c * powerTail L j), one_div c, Real.log_inv, Real.log_inv,
    Real.log_mul hc.ne' hx.ne', powerTail, Real.log_rpow (by positivity)]
  have hp := sub_pos.mpr L.hp
  field_simp
  ring

theorem logClock_bounds (hL : 0 < L.x) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hl : c * powerTail L j ≤ T - t / √b)
    (hu : T - t / √b ≤ C * powerTail L j) :
    (1/(√b*C)) ^ (1 / (L.p-1) : ℝ) * (L.x+j) ≤ logClock L.p (√b*T) t ∧
    logClock L.p (√b*T) t ≤ (1/(√b*c)) ^ (1 / (L.p-1) : ℝ) * (L.x+j) := by
  have hz := sub_pos.mpr L.hp
  have hr := Real.sqrt_pos_of_pos hb
  have hh := powerTail_pos hL j
  have ht : √b * T - t = √b * (T - t / √b) := by rw [mul_sub, mul_div_cancel₀ _ hr.ne']
  have hv : √b * c * powerTail L j ≤ √b * T - t := by
    rw [ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hr.le
  have hw : √b * T - t ≤ √b * C * powerTail L j := by
    rw [ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hr.le
  have hp := (mul_pos (mul_pos hr hc) hh).trans_le hv
  rw [← power_root hL (mul_pos hr hC), ← power_root hL (mul_pos hr hc), logClock]
  exact ⟨Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hp hw) (by positivity),
    Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) hv) (by positivity)⟩

/-- A fixed multiplicative envelope costs only a bounded error after
taking logarithms. No estimate on single active components is needed. -/
theorem eventually_log_linear (ha : 1 < a) (hR : 0 < R) (hm : 0 < m) (hM : 0 < M)
    (hp : 0 < p) (L : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ z : ℝ, m * (R * a^j)^p ≤ z → z ≤ M * (R * a^j)^p →
      0 < z ∧ p * log a / 2 * (L+j) ≤ log z ∧ log z ≤ 2 * (p * log a) * (L+j) := by
  have ha' := zero_lt_one.trans ha
  have hx := mul_pos hp (Real.log_pos ha)
  have ht : Tendsto (fun j : ℕ => p * log a * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hx
  filter_upwards [ht.eventually (eventually_ge_atTop (p * log a * L - 2 * (log m + p * log R))),
    ht.eventually (eventually_ge_atTop (log M + p * log R - 2 * (p * log a) * L))]
    with j h₁ h₂ z hl hu
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < m * (R * a^j)^p) hl
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log hz hu
  rw [Real.log_mul hm.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_pow] at hlo
  rw [Real.log_mul hM.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_pow] at hhi
  exact ⟨hz, by linarith only [hlo, h₁], by linarith only [hhi, h₂]⟩

def LogBounds (p S : ℝ) (z : ℝ → ℝ) : Prop :=
  ∃ l > 0, ∃ u > 0, ∀ᶠ t in 𝓝[<] S, 0 < z t ∧
    l * logClock p S t ≤ log (z t) ∧ log (z t) ≤ u * logClock p S t

theorem LogBounds.isTheta {z : ℝ → ℝ} (h : LogBounds p T z) :
    Asymptotics.IsTheta (𝓝[<] T) (fun t => log (z t)) (fun t => (1/(T-t))^(1 / (p-1) : ℝ)) := by
  change Asymptotics.IsTheta (𝓝[<] T) (fun t => log (z t)) (logClock p T)
  obtain ⟨c, hc, C, _, he⟩ := h
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩
  · filter_upwards [he, eventually_mem_nhdsWithin] with t ht htt
    have hpos : 0 < T - t := sub_pos.mpr (show t < T from htt)
    have hp : 0 ≤ logClock p T t := by unfold logClock; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hc.le hp).trans ht.2.1),
      Real.norm_eq_abs, abs_of_nonneg hp]
    exact ht.2.2
  · filter_upwards [he, eventually_mem_nhdsWithin] with t ht htt
    have hpos : 0 < T - t := sub_pos.mpr (show t < T from htt)
    have hp : 0 ≤ logClock p T t := by unfold logClock; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs,
      abs_of_nonneg ((mul_nonneg hc.le hp).trans ht.2.1)]
    exact (le_inv_mul_iff₀ hc).mpr ht.2.1

#print axioms logClock_bounds
#print axioms eventually_log_linear
#print axioms LogBounds.isTheta

end Kirchhoff.Gevrey.Scale
