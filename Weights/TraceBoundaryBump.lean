module

public import Weights.DomainTests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# A smooth one-dimensional test with a nonzero boundary slope

The function has compact support and is decreasing on the positive
half-line. Its derivative at the origin equals minus one.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set Filter Real
open scoped ContDiff Topology

def fall (r t : ℝ) : ℝ :=
  (r-t) * smoothTransition (2*(r-t)/r) * smoothTransition (2*(r+t)/r)

variable {r t : ℝ}

theorem fall_smooth (r : ℝ) : ContDiff ℝ ∞ (fall r) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => r - t) := contDiff_const.sub contDiff_id
  have ha : ContDiff ℝ ∞ (fun t : ℝ => r + t) := contDiff_const.add contDiff_id
  exact (hs.mul (smoothTransition.contDiff.comp ((contDiff_const.mul hs).div_const r))).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul ha).div_const r))

theorem fall_right (hr : 0 < r) (ht : r ≤ t) : fall r t = 0 := by
  have h : 2*(r-t)/r ≤ 0 := (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  simp only [fall,smoothTransition.zero_of_nonpos h,mul_zero,zero_mul]

theorem fall_left (hr : 0 < r) (ht : t ≤ -r) : fall r t = 0 := by
  have h : 2*(r+t)/r ≤ 0 := (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  simp only [fall,smoothTransition.zero_of_nonpos h,mul_zero]

theorem fall_nonneg (hr : 0 < r) (t : ℝ) : 0 ≤ fall r t := by
  rcases le_total r t with ht|ht
  · exact (fall_right hr ht).ge
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (smoothTransition.nonneg _))
    (smoothTransition.nonneg _)

theorem fall_antitone (hr : 0 < r) : AntitoneOn (fall r) (Ioi 0) := by
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      fall r t = (r-t) * smoothTransition (2*(r-t)/r) := by
    have : 0 < t := ht
    rw [fall,smoothTransition.one_of_one_le
      (show 1 ≤ 2*(r+t)/r from (le_div_iff₀ hr).mpr (by linarith)),mul_one]
  intro x hx y hy hxy
  by_cases h : r ≤ y
  · rw [fall_right hr h]
    exact fall_nonneg hr x
  rw [he x hx,he y hy]
  exact mul_le_mul (by linarith) (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hr.le))
    (smoothTransition.nonneg _) (by linarith)

theorem fall_deriv_nonpos (hr : 0 < r) (ht : 0 < t) : deriv (fall r) t ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioi (show t ∈ Ioi (0:ℝ) from ht)]
  exact (fall_antitone hr).derivWithin_nonpos

theorem fall_deriv_zero (hr : 0 < r) : deriv (fall r) 0 = -1 := by
  have hh : fall r =ᶠ[𝓝 0] (fun t => r - t) := by
    filter_upwards [Ioo_mem_nhds (show -(r/2) < 0 by linarith)
      (show 0 < r/2 by linarith)] with t ht
    have ha : 1 ≤ 2*(r-t)/r := (le_div_iff₀ hr).mpr (by linarith [ht.2])
    have hb : 1 ≤ 2*(r+t)/r := (le_div_iff₀ hr).mpr (by linarith [ht.1])
    rw [fall,smoothTransition.one_of_one_le ha,smoothTransition.one_of_one_le hb,mul_one,mul_one]
  rw [hh.deriv_eq]
  exact ((hasDerivAt_id' (0:ℝ)).const_sub r).deriv

end Kirchhoff.Weights.Domains.TraceBoundary
