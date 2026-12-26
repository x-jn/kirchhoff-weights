module

public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Gevrey.ScalePath
public import Kirchhoff.Gevrey.ScaleRounding
public import Kirchhoff.Gevrey.ScaleFeedback

@[expose] public section

/-!
# Uniform numerical bounds for a fixed parameter box

The shift, band width, multiplicative constants and error tolerance
are fixed first. All statements below apply before any choice of the
finite cutoff, and simultaneously to every eligible list of counts.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open Cascade (Label)
open Cascade.Trial (Mode)
open Cascade.Frequencies (Admissible ρ)

variable {B : Box} {K J N R : ℕ} {w : ℕ → ℕ} {δ : ℝ}

/-- The margin between two powers of the passive radius absorbs a far
amplification and any additional constant. -/
theorem eventually_absorb_power {a : ℝ} {L : Shift} {r ξ : ℝ} (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (m n : ℕ)
    (hgap : (n:ℝ)*r + ξ < (m:ℝ)*r) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ l : ℕ,
      exp (ξ * H a L J l) * (C * rad a L r J l ^ m) ≤ δ * rad a L r J l ^ n := by
  have hq : 0 < (m:ℝ)*r - ξ - (n:ℝ)*r := by linarith only [hgap]
  filter_upwards [eventually_scaled_rad ha hL hg hq C 0 hδ] with J h l
  have hu := h l
  rw [pow_zero, mul_one] at hu
  rw [mul_left_comm, rad_pow, rad_pow, rad_amplified]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (rad_pos ..).le)
  rw [mul_assoc, rad_mul, sub_add_cancel]

/-- This is the scalar inequality in Clipping.RawBounds.of_band_far for
the corrected exterior coordinate, which has size at most R⁴. -/
theorem eventually_raw (B : Box) (M b : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ l : ℕ,
      exp (B.ξ * B.H J l) * (2 * (M/b) * B.rad J l ^ 4) ≤ B.rad J l := by
  have hg : (1:ℕ)*B.r + B.ξ < (4:ℕ)*B.r := by
    push_cast
    linarith only [B.hξr, B.hr]
  simpa only [one_mul, pow_one] using
    eventually_absorb_power B.ha B.hshift B.hratio 4 1 hg (2 * (M/b)) zero_lt_one

theorem one_le_far (B : Box) (J l : ℕ) : 1 ≤ exp (B.ξ * B.H J l) :=
  Real.one_le_exp_iff.mpr (mul_nonneg B.hξ.le (H_nonneg ..))

/-- The constant in the slow constraints is independent of both the
integer scaling and the cutoff. -/
def slowCost (B : Box) : ℝ :=
  Cascade.Far.slowBound B.β B.E B.a B.U B.D * (3 * B.U / 2)

theorem slowCost_pos (B : Box) : 0 < slowCost B :=
  mul_pos (Cascade.Far.slowBound_pos B.β B.E B.a B.U B.hD)
    (div_pos (mul_pos (by norm_num) B.hU) (by norm_num))

theorem slowCost_bound (p : Pattern B K) (he : Admissible R p.freq) (j : ℕ) (i : Label) :
    (p.data J R N w).C * (p.data J R N w).ρ j i ≤ slowCost B * (B.a^i.1 / B.a^j) := by
  rw [slowCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (scaled_abs B.ha he (fun i => (p.bounds i).2) j i))
    (Cascade.Far.slowBound_pos B.β B.E B.a B.U B.hD).le

/-- The frequency residuals need no condition on the period or the size of
the array in addition to the fixed box and an admissible integer scale. -/
theorem eventually_box_rounding (B : Box) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {R : ℕ}, exp (4 * J) ≤ (R:ℝ) →
      ∀ {K : ℕ} (p : Pattern B K), Admissible R p.freq → ∀ (j : ℕ) (i : Label),
        |ρ R p.freq B.a j i - p.freq i / B.a^j| ≤ δ * B.tol J j ∧
        |ρ R p.freq B.a j i - p.freq i / B.a^j| ≤ δ * eps J ^ 2 := by
  filter_upwards [eps_tendsto.eventually_le_const hδ] with J he R hR K p h j i
  have hp := eps_pos J
  have hu (n : ℕ) (hn : n ≠ 0) : eps J ^ n / 2 ≤ δ := by
    linarith only [hp, he, pow_le_of_le_one hp.le (eps_le_one J) hn]
  exact ⟨(rounding_tol B.ha₀ h hR j i).trans
    (mul_le_mul_of_nonneg_right (hu 3 (by decide)) (tol_pos B.ha₀ J j).le),
    (rounding_box B.ha h hR j i).trans
      (mul_le_mul_of_nonneg_right (hu 2 (by decide)) (sq_nonneg _))⟩

/-- A common threshold for all purely scalar costs in the finite
comparison, including the far amplification, dominant passive moments,
the derivative at an old projection and the recent projection itself. -/
structure Estimates (B : Box) (K J : ℕ) (C δ : ℝ) : Prop where
  positive : 1 ≤ J
  small : C * eps J ≤ δ
  waits : ∀ w, Causal.Window K (B.base J) w → Waits B.a B.shift K J w
  phase : ∀ j k : ℕ, j ≤ k → C * B.H J j * B.tol J k ≤ δ
  recent : ∀ l k : ℕ, k ≤ l + (K+3) → B.rad J l ≤ δ * B.tol J k
  high : ∀ {N : ℕ} (P : Finset (Mode N)) (k : ℕ), (∀ i ∈ P, k ≤ i.val.1) →
    (∑ i ∈ P, B.rad J i.val.1 ^ 2) ≤ δ * B.tol J k
  slow : ∀ {N : ℕ} (P : Finset (Mode N)) (k : ℕ),
    (∑ i ∈ P, (B.a ^ i.val.1 / B.a ^ k) * B.rad J i.val.1 ^ 2) ≤ δ * B.tol J k
  feedback : ∀ {N : ℕ} (P : Finset (Mode N)),
    (∑ i ∈ P, exp (2*B.ξ * B.H J i.val.1) * B.rad J i.val.1) ≤ δ
  derivative : ∀ l : ℕ, B.H J l * B.rad J l ≤ δ
  passive : ∀ (l k : ℕ) (D : ℝ), 0 ≤ D →
    exp (-(2*B.ξ) * B.H J l) * (C * exp (B.ξ * B.H J l) *
      ((1 + (J:ℝ)^2 * B.a^l * B.rad J l) * D + (B.a^l/B.a^k) * B.rad J l)) ≤
      δ * D + δ * B.tol J k

theorem eventually_estimates (B : Box) (K : ℕ) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, Estimates B K J C δ := by
  have hq : 2 * B.ξ < B.r := by linarith only [B.hξ, B.hξr]
  filter_upwards [eventually_ge_atTop 1, eventually_eps C hδ,
    eventually_waits B.ha B.hshift B.hratio K,
    eventually_H_tol B.ha B.hshift B.hratio C hδ,
    eventually_rad_tol B.ha B.hshift B.hratio B.hr (K+3) hδ,
    eventually_high B.ha B.hshift B.hratio B.hr hδ,
    eventually_slow B.ha B.hshift B.hratio B.hr hδ,
    eventually_amplified B.ha B.hshift B.hratio hq hδ,
    eventually_H_rad B.ha B.hshift B.hratio B.hr 0 hδ,
    eventually_passive_comparison B.ha B.hshift B.hratio B.hr B.hξ C hδ]
    with J hJ he hw hp hr hh hs hf hd hc
  exact ⟨hJ, he, hw, hp, hr, hh, hs, hf, by simpa only [pow_zero, mul_one] using hd, hc⟩

#print axioms eventually_raw
#print axioms slowCost_bound
#print axioms eventually_box_rounding
#print axioms eventually_estimates

end Kirchhoff.Gevrey.Scale
