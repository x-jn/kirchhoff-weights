module

public import Kirchhoff.Gevrey.TraceReverse
public import Kirchhoff.Gevrey.ScaleTime

@[expose] public section

/-!
# Frequency times duration on the remaining fixed-width window

For a label from packet j the cost of each subsequent generation k is
bounded by C H j. The physical frequency and the inverse physical time
unit cancel. Summing over the first K+2 such generations costs a single
multiple of H j, uniformly in the endpoint of the finite system.
-/

noncomputable section
namespace Kirchhoff.Gevrey.TraceReverse

open Real Duration Scale
open Cascade.Trial.ArcTable (fixedUpper)
open FixedTerminal (Approximation)

variable {β E a : ℝ} {L : Shift} {R u U : ℝ} {J W j k n N : ℕ} {P : Approximation β E}

def rate (a u U : ℝ) (W : ℕ) := 16 * U * u * (3 + 2*(W:ℝ) + 2*a)

theorem rate_pos (ha : 1 < a) (hu : 0 < u) (hU : 0 < U) (W : ℕ) :
    0 < rate a u U W := by
  have := zero_lt_one.trans ha
  unfold rate
  positivity

theorem step_loss (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u) (hf : freq n ≤ U * (R * a^j))
    (hj : j ≤ k) (hk : k < N) :
    2 * freq n * P.d N k ≤ rate a u U W * H a L J j := by
  have ha' := zero_lt_one.trans ha
  have hN := (P.duration N k hk).2
  rw [hhi] at hN
  have hb := hN.trans (time_envelopes ha hL hg hJ hR zero_lt_one hu W k).2
  have ht : P.d N k ≤ timeHi J W a L R u / (L.x+j)^L.p := by
    apply hb.trans
    exact div_le_div_of_nonneg_left (by unfold timeHi; positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) (add_le_add_right (Nat.cast_le.mpr hj) L.x) L.pos.le)
  have hd := (P.lo_pos k).le.trans (P.duration N k hk).1
  calc
    _ ≤ 2 * (U * (R * a^j)) * (timeHi J W a L R u / (L.x+j)^L.p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) ht hd (by positivity)
    _ = rate a u U W * ((J:ℝ)^2 * a^j * FarSum.profile L j) := by
      rw [rate, timeHi, FarSum.profile, Real.div_rpow hL.le (by positivity)]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H_lower a L J j) (rate_pos ha hu hU W).le

theorem window_loss (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u) (hf : freq n ≤ U * (R * a^j))
    (hk : j + k ≤ N) :
    start (P.d N) j ≤ start (P.d N) (j+k) ∧
    2 * freq n * (start (P.d N) (j+k) - start (P.d N) j) ≤
      ((k:ℝ) * rate a u U W) * H a L J j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hjk : j+k < N := by omega
    have h := ih hjk.le
    have hh := step_loss ha hL hg hJ hR hu hU hhi hf (Nat.le_add_right j k) hjk
    rw [← Nat.add_assoc,Nat.cast_succ]
    refine ⟨h.1.trans (step P hjk),?_⟩
    rw [start_succ]
    linarith only [h.2,hh]

theorem near (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u) (hf : freq n ≤ U * (R * a^j))
    (hk : j + k ≤ N) :
    mass P N n (start (P.d N) j) ≤ exp (((k:ℝ) * rate a u U W) * H a L J j) *
      mass P N n (start (P.d N) (j+k)) := by
  obtain ⟨ht,hc⟩ := window_loss ha hL hg hJ hR hu hU hhi hf hk
  exact (backward P N n ht).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc) (mass_nonneg ..))

end Kirchhoff.Gevrey.TraceReverse

#print axioms Kirchhoff.Gevrey.TraceReverse.near
