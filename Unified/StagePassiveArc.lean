module

public import Unified.StageLossDistance

@[expose] public section

/-!
# The same pair of old stops tested at any label

A padded trace may be tested even when the model coordinate is zero.
The section distance is estimated before the test frequency is
introduced. The comparison then gives the three bounds needed in
the band, before the past band, and after the future band.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Damping.Waits Damping.Arcs Real

structure Test (a R β γ ω L : ℝ) (l : ℕ) : Prop where
  positive : 0 < ω
  bound : ω ≤ L * Damping.Waits.freq R a l
  shear : |√β * γ / ω| ≤ 1
  tilt : 2 * (√β * γ / ω) ^ 2 ≤ β

variable {a R α β γ ω L r J E z F C : ℝ} {V S H : ℕ → ℝ} {l j K : ℕ}

theorem Test.ratio (u : Test a R β γ ω L l) (h : Schedule a R V S H) (hL : 0 ≤ L)
    (hj : l ≤ j+K+1) : |ω / Damping.Waits.freq R a j| ≤ L * a^(K+1) := by
  have hf := freq_pos h.rpos h.apos j
  rw [abs_of_pos (div_pos u.positive hf),div_le_iff₀ hf]
  have hi := freq_mono h.rpos.le h.growth.le (show l ≤ j+(K+1) by omega)
  refine u.bound.trans ((mul_le_mul_of_nonneg_left hi hL).trans_eq ?_)
  unfold Damping.Waits.freq
  rw [pow_add]
  ring

theorem Test.slow (u : Test a R β γ ω L l) (h : Schedule a R V S H) (j : ℕ) :
    |ω / Damping.Waits.freq R a j| ≤ L * Damping.Waits.freq R a l * err V R a j := by
  have hf := freq_pos h.rpos h.apos j
  rw [abs_of_pos (div_pos u.positive hf),div_eq_mul_inv]
  exact mul_le_mul u.bound (clock_le_err h.rpos h.growth h.one j) (inv_pos.mpr hf).le
    (u.positive.le.trans u.bound)

theorem Test.fast (u : Test a R β γ ω L l) (h : Schedule a R V S H) (j : ℕ) :
    |ω / Damping.Waits.freq R a j| ≤ L * Damping.Waits.freq R a l := by
  have hf := freq_pos h.rpos h.apos j
  rw [abs_of_pos (div_pos u.positive hf)]
  exact (div_le_self u.positive.le (one_le_freq h.scale h.growth.le j)).trans u.bound

/-- Numerical conditions on one gain for all the old comparisons. -/
structure Gains (a L F C J E : ℝ) (K : ℕ) : Prop where
  chart : J+E+1 ≤ F
  scale : L ≤ C
  factor : 2 * L * L * a^(K+1) ≤ C

structure OldStep (a R α β γ ω L J E z : ℝ) (S : ℕ → ℝ) (l j : ℕ)
    (D D' : ℝ) (T U : Op) : Prop where
  test : Test a R β γ ω L l
  arcs : ∃ (r : ℝ) (b : Loss.Old r), b.β = β ∧
    b.Trial a R α L z E J S ∧
    |durationLip b.H b.T b.m b.ν| ≤ L ∧
    |reducedLip b.H b.T b.m b.ν| ≤ L ∧ D = b.t ∧ D' = b.s ∧
    T = ofPairOp (b.actualReduced (√β*γ/ω) (ω / Damping.Waits.freq R a j)) ∧
    U = ofPairOp (b.modelReduced (√β*γ/ω) (ω / Damping.Waits.freq R a j))

namespace OldStep

variable {D D' : ℝ} {T U : Op} (b : OldStep a R α β γ ω L J E z S l j D D' T U)
  (h : Schedule a R V S H) (hm : Loss.Moments a R α L S)
  (hg : Gains a L F C J E K) (hz : 0 ≤ z) (hF : 0 ≤ F)

include b h hm hg hz hF

theorem estimate :
    |D-D'| ≤ C * (F*z) ∧
    ‖T-U‖ ≤ 2*L * |ω / Damping.Waits.freq R a j| * (F*z) := by
  obtain ⟨r,x,hβ,hx,hd,hr,rfl,rfl,rfl,rfl⟩ := b.arcs
  have hδ : x.δ ≤ 1 * (F*z) := by
    rw [one_mul]
    exact (x.delta_le h hm hz hx).trans (mul_le_mul_of_nonneg_right hg.chart hz)
  have he := mul_nonneg hF hz
  refine ⟨x.duration he hδ (by rw [mul_one]; exact hd.trans hg.scale),?_⟩
  rw [← map_sub]
  have ht : 2 * (√β * γ / ω) ^ 2 ≤ x.β := b.test.tilt.trans_eq hβ.symm
  have hp := x.reduced (B := L) he hδ (by rw [mul_one]; exact hr) b.test.shear ht
    (ω / Damping.Waits.freq R a j)
  exact (ofPairOp_bound _).trans
    ((mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem near (hj : l ≤ j+K+1) : ‖T-U‖ ≤ C * (F*z) := by
  have hL := hm.nonneg
  refine (b.estimate h hm hg hz hF).2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz))
  exact (mul_le_mul_of_nonneg_left (b.test.ratio h hL hj)
    (by positivity : 0 ≤ 2*L)).trans ((mul_assoc _ _ _).symm.trans_le hg.factor)

theorem past : ‖T-U‖ ≤ C * Damping.Waits.freq R a l * (F*z) := by
  have hL := hm.nonneg
  have ht : 2*L*L ≤ C := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*L*L)
    (one_le_pow₀ h.growth.le)).trans hg.factor
  refine (b.estimate h hm hg hz hF).2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz))
  exact (mul_le_mul_of_nonneg_left (b.test.fast h j) (by positivity : 0 ≤ 2*L)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ht (freq_pos h.rpos h.apos l).le))

theorem future : ‖T-U‖ ≤ C * Damping.Waits.freq R a l * (err V R a j * (F*z)) := by
  have hL := hm.nonneg
  have ht : 2*L*L ≤ C := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*L*L)
    (one_le_pow₀ h.growth.le)).trans hg.factor
  refine (b.estimate h hm hg hz hF).2.trans ?_
  rw [← mul_assoc (C * Damping.Waits.freq R a l)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz)
  refine (mul_le_mul_of_nonneg_left (b.test.slow h j) (by positivity : 0 ≤ 2*L)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (freq_pos h.rpos h.apos l).le)
    (h.errpos j).le

end OldStep
end Kirchhoff.Unified.Stage.Passive
