module

public import Kirchhoff.Gevrey.NecessaryLogDefs

@[expose] public section

/-!
# Large logarithmic amplitudes near the terminal time

A mean-value argument on an arbitrarily short terminal subinterval
replaces a choice of global maximizers. It gives a point to the left of
the observation time with squared amplitude at least its accumulated
moment. The remaining time at this point can only increase the bound.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter Kirchhoff.Gevrey.Scale
open scoped Topology

variable {X : Flow} {T p r : ℝ}

private theorem log_threshold_eq_point {E : ℝ} (hp : 1 < p) (hr : 0 < r)
    (he : 0 < E) : (2 * logPoint E p r) ^ (p-1) = logThreshold E p r := by
  have hk := sub_pos.mpr hp
  have h8 : 0 < 8*r / (E*(p-1)) := by positivity
  have h2 : p+2 = p-1 + ((3:ℕ) : ℝ) := by push_cast; ring
  unfold logPoint logThreshold
  rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
    Real.rpow_inv_rpow h8.le hk.ne', h2, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_natCast]
  ring

private theorem Valid.late_mean_value (h : X.Valid T) {a t : ℝ}
    (ha : 0 < a) (hat : a < t) (ht : t < T) (hw : T - 1/2 < a)
    (hF : 2 * X.F a < X.F t) (hpos : 0 < X.F t) :
    ∃ v ∈ Ioo a t, X.F t ≤ X.M v ^ 2 := by
  have hd (v : ℝ) (hv : v ∈ Icc a t) : HasDerivAt X.F (X.M2 v) v :=
    (h.F_deriv ⟨ha.le.trans hv.1, hv.2.trans_lt ht⟩).hasDerivAt
      (Ici_mem_nhds (ha.trans_le hv.1))
  obtain ⟨v, hv, hmv⟩ := exists_hasDerivAt_eq_slope X.F X.M2 hat
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => hd v (Ioo_subset_Icc_self hv))
  refine ⟨v, hv, ?_⟩
  rw [h.sq ⟨(ha.trans hv.1).le, hv.2.trans ht⟩, hmv, le_div_iff₀ (sub_pos.mpr hat)]
  have hshort : t - a < 1/2 := by linarith
  linarith only [hF, mul_lt_mul_of_pos_left hshort hpos]

private theorem log_point_compare {v t F M b : ℝ} (hp : 1 < p)
    (hvt : v < t) (ht : t < T) (hF : 1 < F) (hm : F ≤ M^2)
    (hb : 0 ≤ b) (hl : (2*b)^(p-1) < (T-t) * (log F)^(p-1)) :
    b < (T-v)^(1/(p-1):ℝ) * log M := by
  have hk := sub_pos.mpr hp
  have hx := sub_pos.mpr ht
  have hlog := Real.log_le_log (zero_lt_one.trans hF) hm
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hL := Real.log_pos hF
  have he : (T-t) * (log F)^(p-1) = ((T-t)^(1/(p-1):ℝ) * log F)^(p-1) := by
    rw [Real.mul_rpow (by positivity) hL.le, one_div, Real.rpow_inv_rpow hx.le hk.ne']
  rw [he] at hl
  have hu := (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hk).mp hl
  have hscaled := mul_le_mul_of_nonneg_left hlog
    (Real.rpow_nonneg hx.le (1/(p-1):ℝ))
  have htime := Real.rpow_le_rpow hx.le (sub_le_sub_left hvt.le T)
    (show 0 ≤ (1/(p-1):ℝ) by positivity)
  have hM : 0 < log M := by linarith only [hL, hlog]
  linarith only [hu, hscaled, mul_le_mul_of_nonneg_right htime hM.le]

/-- The integral estimate bounds the limit superior of the scaled logarithm
from below. The conclusion also covers an infinite limit superior. -/
theorem Valid.log_point (h : X.Valid T) (hp : 1 < p) (hr : 0 < r) (he : 0 < X.E)
    (hf : Tendsto X.F (𝓝[<] T) atTop) (hi : X.LogIntegral T p r) : X.LogFrequent T p r := by
  intro b hb
  have hk := sub_pos.mpr hp
  have hpos : 0 < logPoint X.E p r := by unfold logPoint; positivity
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hB' : B < logPoint X.E p r := max_lt hb hpos
  have hstrict : (2*B)^(p-1) < logThreshold X.E p r := by
    rw [← log_threshold_eq_point hp hr he]
    exact Real.rpow_lt_rpow (by positivity) (by linarith) hk
  obtain ⟨d, hd, hd'⟩ := exists_between hstrict
  rw [frequently_iff_forall_eventually_exists_and]
  intro q hq
  obtain ⟨a₀, ha₀, hq'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hq
  obtain ⟨a, ha, haT⟩ := exists_between
    (max_lt (max_lt (show a₀ < T from ha₀) h.positive)
      (sub_lt_self T (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨ha', hw⟩ := max_lt_iff.mp ha
  obtain ⟨h₀, ha⟩ := max_lt_iff.mp ha'
  obtain ⟨t, ht, hF, hF', hd''⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT haT)).and
      ((hf.eventually (eventually_gt_atTop (2*X.F a))).and
        ((hf.eventually (eventually_gt_atTop 1)).and (hi d hd')))).exists
  obtain ⟨v, hv, hmv⟩ := h.late_mean_value ha ht.1 ht.2 hw hF (zero_lt_one.trans hF')
  exact ⟨v, (le_max_left _ _).trans_lt
    (log_point_compare hp hv.2 ht.2 hF' hmv hB (hd.trans_le hd'')),
    hq' ⟨h₀.trans hv.1, hv.2.trans ht.2⟩⟩

#print axioms Valid.log_point

end Kirchhoff.Necessary.Flow
