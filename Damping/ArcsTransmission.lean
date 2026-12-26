module

public import Damping.ArcsReduced
public import Damping.TransferShear

@[expose] public section

/-!
# Physical transfer operators of a single arc

The reduced operator agrees with the operator in products of old
generations. The physical operator restores the damping exponential.
A continuous extension from the common interval is sufficient. Its
choice has no effect on any transfer during that interval.
-/

noncomputable section

namespace Damping.Arcs

open Set Transfer Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Cascade.PassiveTransfer (Pair Op)
open Kirchhoff.Weights.Old (Period)

variable {H T k l ρ η d e t s ε : ℝ} {c b x v : ℝ → ℝ}

theorem Tilt.congr (hc : Tilt H T k c) (he : EqOn b c (Icc 0 T)) :
    Tilt H T k b := by
  refine ⟨hc.base.congr he, hc.shift.congr ?_, hc.tilt⟩
  intro u hu
  simp only [he hu]

def Rop (k : ℝ) (c : ℝ → ℝ) (ρ t : ℝ) : Op :=
  reduced k (Period.ofPhysical c t) ρ

def Oop (k : ℝ) (c : ℝ → ℝ) (ρ t : ℝ) : Op :=
  Real.exp (-(ρ * k)*t) • Rop k c ρ t

theorem Rop.zero (hc : Continuous c) (ρ k : ℝ) : Rop k c ρ 0 = 1 :=
  reduced_zero hc ρ k

theorem Oop.zero (hc : Continuous c) (ρ k : ℝ) : Oop k c ρ 0 = 1 := by
  simp only [Oop, Rop.zero hc, mul_zero, Real.exp_zero, one_smul]

theorem Rop.solves (hc : Continuous c) (hd : d = ρ * k) (T : ℝ) (z : Pair) :
    Reduced T ρ d c (fun u => (Rop k c ρ u z).1) (fun u => (Rop k c ρ u z).2) :=
  fun t _ => reduced_solves hc hd z t

theorem Oop.solves (hc : Continuous c) (hd : d = ρ * k) (T : ℝ) (z : Pair) :
    Damped T ρ d c (fun u => (Oop k c ρ u z).1) (fun u => (Oop k c ρ u z).2) := by
  subst d
  exact fun t ht => (Rop.solves hc (rfl : ρ * k = ρ * k) T z t ht).restore

theorem Rop.det (hc : Continuous c) (ht : 0 ≤ t) (ρ k : ℝ) :
    (Rop k c ρ t).det = 1 := by
  rw [Directions.pair_det]
  have h := reduced_wronskian (convex_Icc _ _) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    (Rop.solves hc (rfl : ρ*k = ρ*k) t (1, 0))
    (Rop.solves hc (rfl : ρ*k = ρ*k) t (0, 1))
  simpa [Rop.zero hc] using h

theorem Oop.det (hc : Continuous c) (ht : 0 ≤ t) (ρ k : ℝ) :
    (Oop k c ρ t).det = Real.exp (-2*(ρ*k)*t) := by
  rw [Directions.pair_det]
  have h := damped_wronskian (convex_Icc _ _) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    (Oop.solves hc (rfl : ρ*k = ρ*k) t (1, 0))
    (Oop.solves hc (rfl : ρ*k = ρ*k) t (0, 1))
  simpa [Oop.zero hc] using h

theorem Rop.det_plane (hc : Continuous c) (ht : 0 ≤ t) (ρ k : ℝ) :
    (Directions.ofPairOp (Rop k c ρ t)).det = 1 := by
  rw [Directions.ofPairOp_det, Rop.det hc ht]

theorem Damped.identify (h : Damped T ρ d c x v) (hc : Continuous c)
    (hd : d = ρ * k) (ht : t ∈ Icc 0 T) :
    (x t, v t) = Oop k c ρ t (x 0, v 0) := by
  subst d
  refine damped_identify hc ht.1 ?_ (rfl : ρ*k = ρ*k)
  intro u hu
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨(h u (hsub hu)).1.mono hsub, (h u (hsub hu)).2.mono hsub⟩

theorem Damped.transmit (h : Damped T ρ d c x v) (hc : Control H T c)
    (hd : d = ρ * k) (ht : t ∈ Icc 0 T) :
    (x t, v t) = Real.exp (-d*t) • Rop k (extend T c) ρ t (x 0, v 0) := by
  have h' : Damped T ρ d (extend T c) x v := by
    intro u hu
    simpa only [DampedAt, extend_eq c hu] using h u hu
  subst d
  exact h'.identify hc.continuous_extend rfl ht

theorem Tilt.transfer (h : Tilt H T k c) (hc : Continuous c) (ht : t ∈ Icc 0 T)
    (ρ : ℝ) : ‖Rop k c ρ t‖ ≤ 4 * factor H T := by
  have hA := factor_nonneg h.base.pos.le T
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hh := h.norm (rfl : ρ*k = ρ*k) (Rop.solves hc rfl T z) ht
  rw [Rop.zero hc] at hh
  exact hh

theorem Tilt.transfer_increment (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ρ : ℝ) :
    ‖Rop k c ρ t - Rop k c ρ s‖ ≤ 4 * (1+H) * factor H T * |ρ| * |t-s| := by
  have hH := h.base.pos
  have hA := factor_nonneg hH.le T
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hh := h.increment (rfl : ρ*k = ρ*k) (Rop.solves hc rfl T z) ht hs
  rw [Rop.zero hc] at hh
  exact hh.trans_eq (by
    change |ρ| * (1+H)*(4 * factor H T * ‖z‖) * |t - s| = _
    ring)

theorem Tilt.near_identity (h : Tilt H T k c) (hc : Continuous c)
    (ht : t ∈ Icc 0 T) (ρ : ℝ) :
    ‖Rop k c ρ t - 1‖ ≤ 4 * (1+H) * factor H T * |ρ| * t := by
  have hh := h.transfer_increment hc ht (left_mem_Icc.mpr h.base.time) ρ
  rwa [Rop.zero hc, sub_zero, abs_of_nonneg ht.1] at hh

theorem Control.original (h : Control H T c) (hc : Continuous c) (ht : t ∈ Icc 0 T)
    (hd : 0 ≤ ρ * k) : ‖Oop k c ρ t‖ ≤ factor H T := by
  refine ContinuousLinearMap.opNorm_le_bound _ (factor_nonneg h.pos.le T) fun z => ?_
  have hh := h.damped hd (Oop.solves hc rfl T z) ht
  rw [Oop.zero hc] at hh
  exact hh

def scaleDiff (H T ρ η d e ε τ : ℝ) :=
  8 * factor H T ^ 2 * T * discrepancy H ρ η d e ε +
    4 * (1+H) * factor H T * |η| * τ

theorem scaleDiff_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hε : 0 ≤ ε) (ρ η d e τ : ℝ)
    (hτ : 0 ≤ τ) : 0 ≤ scaleDiff H T ρ η d e ε τ := by
  have := factor_nonneg hH T
  have := discrepancy_nonneg hH hε ρ η d e
  unfold scaleDiff
  positivity

/-- This includes comparison with ideal undamped transfers (l = e = 0).
At fixed frequency and ratio the right side contains an overall |ρ|. -/
theorem Tilt.transfer_compare (h : Tilt H T k c) (h' : Tilt H T l b)
    (hc : Continuous c) (hb : Continuous b) (hd : d = ρ * k) (he : e = η * l)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖Rop k c ρ t - Rop l b η s‖ ≤ scaleDiff H T ρ η d e ε |t-s| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (scaleDiff_nonneg h.base.pos.le h.base.time hε _ _ _ _ _ (abs_nonneg _)) fun z => ?_
  have hh := h.stop h' hd he (Rop.solves hc hd T z) (Rop.solves hb he T z) hε hcb ht hs
  rw [Rop.zero hc, Rop.zero hb] at hh
  have hz : amp (z.1-z.1) (z.2-z.2) = 0 := by simp [amp_eq]
  simp only [show (1:Op) z = z from rfl, hz] at hh
  exact hh.trans_eq (by
    change 2 * factor H T * (2 * 0 +
      discrepancy H ρ η d e ε * (4 * factor H T * ‖z‖) * T) +
      |η| * (1+H) * (4 * factor H T * ‖z‖) * |t - s| = _
    unfold scaleDiff
    ring)

theorem Tilt.transfer_plane_compare (h : Tilt H T k c) (h' : Tilt H T l b)
    (hc : Continuous c) (hb : Continuous b) (hd : d = ρ * k) (he : e = η * l)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖Directions.ofPairOp (Rop k c ρ t) - Directions.ofPairOp (Rop l b η s)‖ ≤
      2 * scaleDiff H T ρ η d e ε |t-s| := by
  rw [← map_sub]
  exact (Directions.ofPairOp_bound _).trans (mul_le_mul_of_nonneg_left
    (h.transfer_compare h' hc hb hd he hε hcb ht hs) (by norm_num))

def origDiff (H T ρ η d e ε τ : ℝ) :=
  factor H T ^ 2 * T * (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) +
    (|η| * (1+H) + 2 * |e|) * factor H T * τ

theorem Control.original_compare (h : Control H T c) (h' : Control H T b)
    (hc : Continuous c) (hb : Continuous b) (hd : d = ρ * k) (he : e = η * l)
    (hd₀ : 0 ≤ d) (he₀ : 0 ≤ e)
    (hε : 0 ≤ ε) (hcb : ∀ u ∈ Icc 0 T, |c u - b u| ≤ ε)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖Oop k c ρ t - Oop l b η s‖ ≤ origDiff H T ρ η d e ε |t-s| := by
  have hH := h.pos
  have hT := h.time
  have hA := factor_nonneg hH.le T
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold origDiff; positivity) fun z => ?_
  have hh := h.damped_stop h' hd₀ he₀ (Oop.solves hc hd T z)
    (Oop.solves hb he T z) hε hcb ht hs
  rw [Oop.zero hc, Oop.zero hb] at hh
  have hz : amp (z.1-z.1) (z.2-z.2) = 0 := by simp [amp_eq]
  simp only [show (1:Op) z = z from rfl, hz] at hh
  exact hh.trans_eq (by
    change factor H T * (0 + (|ρ| * ε + |ρ - η| * H + 2 * |d - e|) *
      (factor H T * ‖z‖) * T) +
      (|η| * (1+H) + 2 * |e|) * (factor H T * ‖z‖) * |t - s| = _
    unfold origDiff
    ring)

end Damping.Arcs
