module

public import Kirchhoff.Gevrey.DuhamelTrial
public import Kirchhoff.Gevrey.ScaleMoments

@[expose] public section

/-!
# Uniform small gains on the Gevrey clock

At one threshold, before fixing either cutoff or the two trial tables, we
control both the weighted comparison of arbitrary inputs and the comparison
of consecutive inputs from a single trial. The latter keeps the extra
factor of the inverse active frequency.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade Filter Real
open Cascade.Trial
open Cascade.Gluing (Pair)
open Scale (H rad tol rad_pos)

variable {N J : ℕ} {w : ℕ → ℕ} {a : ℝ} {L : Shift} {r q U V M T ε D : ℝ}
    {x : Table N w Pair} {s t : Node N w}

/-- The extra 2 in the common constant covers both initial square sums. -/
structure Moments (a : ℝ) (L : Shift) (r q U V M T ε : ℝ) (J : ℕ) : Prop where
  amplified : ∀ {N} (P : Finset (Mode N)), (cost M T + 2) *
    (∑ i ∈ P, exp (q * H a L J i.val.1) * rad a L r J i.val.1) ≤ ε
  frequency : ∀ {N} (P : Finset (Mode N)), (cost M T + 2) * U *
    (∑ i ∈ P, a^i.val.1 * rad a L r J i.val.1 ^ 2) ≤ ε
  slow : ∀ {N} (P : Finset (Mode N)) (k : ℕ), (cost M T + 2) * (V + 2) *
    (∑ i ∈ P, (a^i.val.1 / a^k) * rad a L r J i.val.1 ^ 2) ≤ ε * tol a J k

theorem eventually_moments (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hr : 0 < r) (hq : q < r) (hU : 0 < U) (hV : 0 ≤ V) (M T : ℝ) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, Moments a L r q U V M T ε J := by
  have hc : 0 < cost M T + 2 := by have := cost_nonneg M T; positivity
  have hu := mul_pos hc hU
  have hv := mul_pos hc (show 0 < V + 2 by positivity)
  filter_upwards [Scale.eventually_amplified ha hL hg hq (div_pos hε hc),
    Scale.eventually_modes ha hL hg hr (zero_lt_one.trans ha) 0 0 (by decide : 0 < 2)
      (div_pos hε hu), Scale.eventually_slow ha hL hg hr (div_pos hε hv)] with J h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · intro N P
    exact (mul_le_mul_of_nonneg_left (h₁ P) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
  · intro N P
    have h := h₂ P
    rw [pow_zero, one_mul, pow_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h hu.le).trans_eq (mul_div_cancel₀ _ hu.ne')
  · intro N P k
    exact (mul_le_mul_of_nonneg_left (h₃ P k) hv.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hv.ne'])

theorem Moments.weighted (h : Moments a L r q U V M T ε J)
    (P : Finset (Mode N)) (p z : Mode N → Pair) (hD : 0 ≤ D)
    (hd : ∀ i ∈ P, rad a L q J i.val.1 * ‖p i - z i‖ ≤ D) :
    (cost M T + 2) * (∑ i ∈ P, rad a L r J i.val.1 * ‖p i - z i‖) ≤ ε * D := by
  have hc := cost_nonneg M T
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.amplified P) hD)
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  have hu := mul_le_mul_of_nonneg_left (hd i hi) (exp_pos (q * H a L J i.val.1)).le
  rw [← mul_assoc, rad, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul] at hu
  rw [mul_comm (exp _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (rad_pos ..).le

theorem Moments.coefficient (h : Moments a L r q U V M T ε J)
    (P : Finset (Mode N)) (ρ : Mode N → ℝ) (hp : ∀ i ∈ P, 0 ≤ ρ i)
    (hu : ∀ i ∈ P, ρ i ≤ U * a^i.val.1) :
    cost M T * (∑ i ∈ P, ρ i * rad a L r J i.val.1 ^ 2) ≤ ε := by
  have hc := cost_nonneg M T
  apply le_trans _ (h.frequency P)
  rw [mul_assoc]
  refine mul_le_mul (by linarith : cost M T ≤ cost M T + 2) ?_
    (Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu i hi) (sq_nonneg _)

/-- The high labels only need the radius bound on each endpoint. On low
labels use the slow-difference condition from the original trial box. -/
theorem box_increment {d : Data N w Pair} (ha : 1 < a) (hV : 0 ≤ V)
    (hx : x ∈ d.box) (hR : d.R = rad a L r J) (hst : Step s t)
    (hv : ∀ i : Mode N, i.val.1 < gen s →
      d.C * d.ρ (gen s) i.val ≤ V * (a^i.val.1 / a^(gen s)))
    {i : Mode N} (hi : i ∈ passiveSet N (edge s)) :
    ‖x s i - x t i‖ ≤ (V + 2) * (a^i.val.1 / a^(gen s)) * rad a L r J i.val.1 := by
  have ha' := zero_lt_one.trans ha
  have hpos := rad_pos a L r J i.val.1
  rcases lt_or_ge i.val.1 (gen s) with hl | hh
  · have h := hx.2.2.1 s t hst i hl
    rw [Data.slow, hR, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((hv i hl).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hpos.le)
  · have hs := d.passive hx s i (mem_passiveSet.mp hi)
    have ht := d.passive hx t i (by rw [← hst.1]; exact mem_passiveSet.mp hi)
    rw [hR] at hs ht
    have hq : 1 ≤ a^i.val.1 / a^(gen s) :=
      (one_le_div (pow_pos ha' _)).mpr (pow_le_pow_right₀ ha.le hh)
    apply (norm_sub_le _ _).trans
    apply (add_le_add hs ht).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right
      ((show 2 ≤ V+2 by linarith).trans (le_mul_of_one_le_right (by positivity) hq)) hpos.le

theorem Moments.adjacent (h : Moments a L r q U V M T ε J)
    {d : Data N w Pair} (ha : 1 < a) (hV : 0 ≤ V)
    (hx : x ∈ d.box) (hR : d.R = rad a L r J) (hst : Step s t)
    (hv : ∀ i : Mode N, i.val.1 < gen s →
      d.C * d.ρ (gen s) i.val ≤ V * (a^i.val.1 / a^(gen s))) :
    (cost M T + 2) * (∑ i ∈ passiveSet N (edge s),
      rad a L r J i.val.1 * ‖x s i - x t i‖) ≤ ε * tol a J (gen s) := by
  have hc := cost_nonneg M T
  apply le_trans _ (h.slow (passiveSet N (edge s)) (gen s))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_left (box_increment ha hV hx hR hst hv hi)
    (rad_pos ..).le).trans_eq (by ring)

end Kirchhoff.Gevrey.Duhamel
