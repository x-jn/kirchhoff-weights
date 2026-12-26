module

public import Kirchhoff.Gevrey.ScaleReserve
public import Kirchhoff.Gevrey.ScaleMoments

@[expose] public section

/-!
# Closing the weighted passive comparison

On the matched prefix the passive norm carries a factor exp(-2ξ H).
This pays for one far transfer and leaves another exponential for
absorbing the error term into the active and passive norms.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter Finset
open Cascade.Trial (Mode)

variable {a : ℝ} {L : Shift} {r ξ δ : ℝ}

/-- Summing the errors of the matching steps gives the same smallness
uniformly over arbitrary subsets of the generations visited. -/
theorem eventually_relative_loss (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (p : ℕ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (s : Finset ℕ) (l : ℕ),
      (∑ j ∈ s, H a L J j * (a^l / a^j)) * rad a L r J l ≤ δ * eps J ^ p := by
  have ha' := zero_lt_one.trans ha
  have := FarSum.total_pos L
  have hc : 0 < 2 * (FarSum.total L) := by positivity
  filter_upwards [eventually_ge_atTop 1, eventually_point_small ha hL hg hr ha' p 2 (div_pos hδ hc)]
    with J hJ h s l
  apply (mul_le_mul_of_nonneg_right (sum_relative ha hL hg hJ s l) (rad_pos ..).le).trans
  have h' := mul_le_mul_of_nonneg_left (h l) hc.le
  rw [← mul_assoc _ (δ / (2 * (FarSum.total L))), mul_div_cancel₀ _ hc.ne'] at h'
  exact (le_of_eq (by ring)).trans h'

/-- For a skipped step the relative frequency times the radius is
negligible compared with the target tolerance, even for an old label. -/
theorem eventually_skip_loss (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ l k : ℕ,
      (a^l / a^k) * rad a L r J l ≤ δ * tol a J k := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_point_small ha hL hg hr ha' 1 0 hδ] with J h l k
  have hu := h l
  rw [pow_zero, one_mul, pow_one] at hu
  rw [tol, ← mul_assoc, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- The factor on the weighted passive variable in the short-arc
comparison can be made arbitrarily small independently of the cutoff. -/
theorem eventually_feedback (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hξr : 2 * ξ < r) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} (P : Finset (Mode N)) (B : ℝ), 0 ≤ B →
      ∀ z : Mode N → ℝ, (∀ i ∈ P, exp (-(2*ξ) * H a L J i.val.1) * z i ≤ B) →
        (∑ i ∈ P, rad a L r J i.val.1 * z i) ≤ δ * B := by
  filter_upwards [eventually_amplified ha hL hg hξr hδ] with J h N P B hB z hz
  apply le_trans _ (mul_le_mul_of_nonneg_right (h P) hB)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hm := mul_le_mul_of_nonneg_left (hz i hi) (Real.exp_pos (2*ξ * H a L J i.val.1)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at hm
  apply (mul_le_mul_of_nonneg_left hm (rad_pos ..).le).trans_eq
  ring

/-- A bound on the raw passive differences implies a small contribution
to their weighted norm. The skip term is retained separately. -/
theorem eventually_passive_comparison (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hr : 0 < r) (hξ : 0 < ξ) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (l k : ℕ) (D : ℝ), 0 ≤ D →
      exp (-(2*ξ) * H a L J l) * (C * exp (ξ * H a L J l) *
        ((1 + (J:ℝ)^2 * a^l * rad a L r J l) * D + (a^l/a^k) * rad a L r J l)) ≤
        δ * D + δ * tol a J k := by
  have ha' := zero_lt_one.trans ha
  filter_upwards [eventually_scaled_rad ha hL hg hξ C 0 (half_pos hδ),
    eventually_point_small ha hL hg hr ha' 0 2 zero_lt_one,
    eventually_skip_loss ha hL hg hr zero_lt_one] with J h h' h'' l k D hD
  have hc := h l
  have hu := h' l
  have hv := h'' l k
  rw [pow_zero, mul_one] at hc
  rw [pow_zero, one_mul, ← mul_assoc] at hu
  rw [one_mul] at hv
  have he : exp (-(2*ξ) * H a L J l) * (C * exp (ξ * H a L J l)) =
      C * rad a L ξ J l := by
    rw [mul_left_comm, ← Real.exp_add, rad]
    congr 2
    ring
  have hp := rad_pos a L r J l
  rw [← mul_assoc, he]
  apply (mul_le_mul hc (add_le_add (mul_le_mul_of_nonneg_right
    (show 1 + (J:ℝ)^2 * a^l * rad a L r J l ≤ 2 by linarith only [hu]) hD) hv)
      (by positivity) (half_pos hδ).le).trans
  linarith only [mul_pos hδ (tol_pos ha' J k)]

/-- Algebraic closure when both the active and the passive estimates
are expressed in terms of their sum. -/
theorem close_comparison {A B C η : ℝ} (ha : A ≤ C * η + (A+B)/4)
    (hb : B ≤ (A+B)/4 + η/4) :
    A + B ≤ (2*C + 1/2) * η := by
  linarith only [ha, hb]

#print axioms eventually_relative_loss
#print axioms eventually_skip_loss
#print axioms eventually_feedback
#print axioms eventually_passive_comparison

end Kirchhoff.Gevrey.Scale
