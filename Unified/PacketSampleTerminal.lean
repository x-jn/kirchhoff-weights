module

public import Damping.SpectralOldPacket
public import Unified.StageSmall

@[expose] public section

/-!
# The terminal reading of the retained history

At the final middle there is no old outgoing flight. The three
active labels of the incoming edge are recent. Their packet widths
supply the small factor in the correction without a velocity estimate
from a fictitious extra flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Weights.Cluster
open Damping.Waits (cutoff le_freq)

variable {a R α : ℝ} {U S W : ℕ → ℝ} {K M l : ℕ}

theorem Ready.tolerance_sq (h : Ready a R α U S W K) (hα : 2*α ≤ R) (l : ℕ) :
    tolerance (Damping.Waits.freq R a l) ≤ cutoff α S l ^ 2 := by
  rw [tolerance,cutoff,sq (Real.exp _),← Real.exp_add,Real.exp_le_exp]
  have hr := hα.trans (le_freq h.rpos.le h.growth.le l)
  have ht := (h.upper l).trans (h.long_le h.small l)
  have hm := mul_le_mul hr ht (zero_le_one.trans (h.Sle l))
    (le_trans (by have := h.alpha; positivity) hr)
  nlinarith only [hm,sq_nonneg (Damping.Waits.freq R a l)]

theorem Ready.cutoff_recent (h : Ready a R α U S W K) (hl : M/4 ≤ l+K+2)
    (p : ℕ → ℕ) (s : ℕ) :
    cutoff α S l ≤ weight a R α U S W p K M s :=
  (Real.self_le_rpow_of_le_one (cutoff_pos ..).le (cutoff_le_one h.toSchedule h.alpha l)
    (by norm_num : (1:ℝ)/4 ≤ 1)).trans ((h.recent h.alpha hl).trans (h.delta_le ..))

theorem Ready.trial_weight_small (h : Ready a R α U S W K) {p : ℕ → ℕ} {s : ℕ}
    (hs : s ≤ Damping.Waits.middle S W p (M+1)) :
    weight a R α U S W p K M s ≤ 2 := by
  exact (h.weight_le hs).trans (mul_le_of_le_one_right zero_le_two
    ((h.err_le _).trans h.small))

variable {I H : ℝ}

def sourceGap (I H : ℝ) := 1 + |I| + 4*H

theorem sourceGap_one (hH : 0 ≤ H) : 1 ≤ sourceGap I H := by
  unfold sourceGap
  linarith only [abs_nonneg I,hH]

theorem Ready.active_correction (h : Ready a R α U S W K)
    (hα : 2*α ≤ R) (hH : 0 ≤ H) {p : ℕ → ℕ}
    {m s : ℕ} {j : Label} {d u : ℝ}
    (he : m < M) (hs : s ≤ Damping.Waits.middle S W p (m+1))
    (hj : j ∈ activeAt m)
    (hu : u ≤ tolerance (Damping.Waits.freq R a j.1))
    (hd : 0 ≤ d) (hb : d ≤ 4*H)
    (hi : s < Damping.Waits.middle S W p M → d ≤ I * weight a R α U S W p K M s) :
    u*d ≤ cutoff α S j.1 * (sourceGap I H * weight a R α U S W p K M s) := by
  have hc := cutoff_pos α S j.1
  have hw := (h.weight_pos α p K M s).le
  have hq := hu.trans (h.tolerance_sq hα j.1)
  by_cases hh : s < Damping.Waits.middle S W p M
  · have ht : u ≤ cutoff α S j.1 := hq.trans (by
      rw [sq]
      exact mul_le_of_le_one_right hc.le (cutoff_le_one h.toSchedule h.alpha _))
    have hI : I ≤ sourceGap I H := by
      unfold sourceGap
      linarith only [le_abs_self I,hH]
    exact mul_le_mul ht ((hi hh).trans (mul_le_mul_of_nonneg_right hI hw)) hd hc.le
  have hm := (Damping.Waits.middle_strictMono S W p).le_iff_le.mp
    ((le_of_not_gt hh).trans hs)
  have hr := h.cutoff_recent (M := M) (l := j.1)
    (by have := mem_active_generation hj; omega) p s
  have hI : 4*H ≤ sourceGap I H := by unfold sourceGap; exact le_add_of_nonneg_left (by positivity)
  rw [sq] at hq
  refine (mul_le_mul_of_nonneg_right hq hd).trans ?_
  rw [mul_assoc,mul_comm _ d]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb.trans hI) hr hc.le (by exact (hd.trans hb).trans hI)) hc.le

end Kirchhoff.Unified.Stage
