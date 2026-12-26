module

public import Unified.WaitFamily
public import Weights.StageWeightClock
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The undamped specialization with arbitrary long waits

The two hypotheses on H give all three of the general waiting-time
conditions at exponent one half. The logarithmic lower bound is needed
only beyond an absolute threshold. No comparison of neighbouring long
waits other than monotonicity is used.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Filter Real Asymptotics Unified.Stage
open Damping.Waits (freq freq_succ)
open scoped Topology

private theorem sqrt_dominates :
    ∀ᶠ x : ℝ in atTop, 1 + Real.log x ^ 2 ≤ Real.sqrt x := by
  have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (4:ℝ),ht.bound (by norm_num : (0:ℝ) < 1/2)]
    with x hx hlog
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have hl := Real.log_nonneg hx₁
  rw [Real.norm_of_nonneg hl,Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _)] at hlog
  have hb := pow_le_pow_left₀ hl hlog 2
  rw [mul_pow,← Real.rpow_mul_natCast hx₀,
    show (1/4:ℝ) * ((2:ℕ):ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hb
  have hh : 2 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx₀]
    norm_num
    exact hx
  linarith only [hh,hb]

variable {a : ℝ} {H : ℝ → ℕ → ℝ}

theorem waits_zero (A : ℝ) (ha : 1 < a)
    (h1 : ∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (freq R a j) ≤ H R j ∧ H R j ≤ H R (j+1))
    (h2 : ∀ᶠ R : ℝ in atTop, Summable (fun j => H R j / freq R a j))
    (hsmall : Tendsto (fun R => ∑' j, H R j / freq R a j) atTop (𝓝 0)) :
    WaitFamily a A (1/2) (fun _ => 0) (fun _ _ => 1)
      (fun R j => Real.sqrt (freq R a j)) H := by
  have hw : ∀ᶠ R : ℝ in atTop, StageWeight.Waits a R (H R) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),h1,h2] with R hR hj hs
    exact ⟨ha,hR,fun j => (hj j).1,monotone_nat_of_le_succ (fun j => (hj j).2),hs⟩
  refine ⟨⟨ha,?_,?_⟩,fun _ _ => le_rfl,by norm_num,by norm_num,?_,?_⟩
  · obtain ⟨x,hx⟩ := eventually_atTop.1 sqrt_dominates
    filter_upwards [hw,eventually_ge_atTop x] with R h hR
    refine ⟨ha,h.scale,fun _ => le_rfl,monotone_const,fun _ => by simpa using ha.le,
      h.short_mono,h.mono,fun j => hx _ (hR.trans (h.frequency_ge j)),h.lower,?_⟩
    simpa only [mul_one] using (show Summable (fun j => H R j / freq R a j) from h.finite)
  · simpa only [mul_one] using hsmall
  · filter_upwards [hw] with R h j
    rw [freq_succ,Real.sqrt_mul (show 0 ≤ freq R a j from (h.frequency_pos j).le),
      ← Real.sqrt_eq_rpow,mul_comm]
  · exact Eventually.of_forall fun _ _ _ _ _ => by simp

end Kirchhoff.Weights.Phase.Atomic
