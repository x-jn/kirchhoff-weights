module

public import Weights.ClusterForecastInitial
public import Unified.PacketForecastEdge
public import Unified.StageSmall

@[expose] public section

/-!
# Uniform scales for the parameter comparison

A discarded packet lies in a recent generation. The Gaussian
width on every such label has both a small amplitude factor
and a full factor of the middle weight.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open Stage Cascade MeasureTheory Weights.Cluster Real Filter
open Damping.Waits (cutoff middle le_freq)
open Finset

variable {a R α β C : ℝ} {U S H : ℕ → ℝ} {K M i : ℕ} {p : ℕ → ℕ}
    {D : Label → Param} {r : Label → ℝ} {j : Label}

theorem tolerance_square (h : Ready a R α U S H K) (hα : α ≤ R) (l : ℕ) :
    tolerance (Damping.Waits.freq R a l) ≤ cutoff α S l ^ 2 := by
  rw [tolerance,cutoff,sq (exp _),← exp_add,exp_le_exp]
  have hr := hα.trans (le_freq h.rpos.le h.growth.le l)
  have hh := (h.upper l).trans (h.long_le h.small l)
  have ht := mul_le_mul hr hh (zero_le_one.trans (h.Sle l)) (h.alpha.le.trans hr)
  nlinarith only [ht]

theorem recent_cutoff (h : Ready a R α U S H K) (hj : j ∉ oldLabels K M) :
    cutoff α S j.1 ≤ delta α S K M := by
  have hl := h.recent h.alpha (show M/4 ≤ j.1+K+2 by
    have := mt mem_old.mpr hj
    omega)
  refine le_trans ?_ hl
  rw [cutoff,Real.rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
  linarith only [mul_nonneg h.alpha.le (zero_le_one.trans (h.Sle j.1))]

theorem active_tube (h : Ready a R α U S H K) (hα : α ≤ R)
    (hj : j ∉ oldLabels K M) {W : ℝ} (hw : delta α S K M ≤ W) :
    tolerance (Damping.Waits.freq R a j.1) ≤ cutoff α S j.1 * W := by
  refine (tolerance_square h hα j.1).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((recent_cutoff h hj).trans hw) (cutoff_pos ..).le

theorem weight_one (h : Ready a R α U S H K)
    (ht : total a R U H ≤ 1/2) (hi : i ≤ middle S H p (M+1)) :
    weight a R α U S H p K M i ≤ 1 := by
  refine (h.weight_le hi).trans ?_
  exact (mul_le_mul_of_nonneg_left ((h.err_le _).trans ht) zero_le_two).trans
    (by norm_num)

theorem delta_one (h : Ready a R α U S H K) (M : ℕ) : delta α S K M ≤ 1 :=
  (h.floor M).trans (pow_le_one₀ (h.errpos _).le ((h.err_le _).trans h.small))

theorem family_shift {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (hf : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label,
      C * (∑ j : I, cutoff α (𝒮 R) j.val.1) ≤ 1 := by
  filter_upwards [family_sum hf hα 0 one_pos hC one_pos] with R h I
  rw [sum_coe_sort I (fun j => cutoff α (𝒮 R) j.1)]
  simpa only [Stage.moment,pow_zero,one_mul,Real.rpow_one] using h I

end Kirchhoff.Unified.Forecast.Packet
