module

public import Kirchhoff.Gevrey.NecessaryLogCutoff
public import Kirchhoff.Gevrey.NecessaryLogODE
public import Kirchhoff.Gevrey.NecessaryLogPoint
public import Kirchhoff.Gevrey.NecessaryLogSplit
public import Kirchhoff.Gevrey.NecessaryLogWeights

@[expose] public section

/-!
# A lower bound at almost analytic regularity and the endpoint obstruction

For arbitrary smooth solutions we quantify the necessary growth at
positive logarithmic radius, including the obstruction at order one.
The result concerns unboundedness of the second moment. No continuation
theorem is used for this direction.
-/

noncomputable section
namespace Kirchhoff.Necessary

open Real Set Filter MeasureTheory Gevrey.Scale
open scoped Topology

variable {T p r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

namespace Flow

theorem physical_log_iff (h : SmoothSolution u T u₀ u₁) :
    (physical T u).LogWeighted p r ↔ PhiData p r u₀ u₁ := by
  have hq (n : ℕ) : coeff (u 0) n = coeff u₀ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (h.initial x (Ioo_subset_Icc_self hx)).1
  have hp (n : ℕ) : coeff (velocity u 0) n = coeff u₁ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (h.initial x (Ioo_subset_Icc_self hx)).2
  simp only [LogWeighted, PhiData, e, physical, hq, hp, add_comm (coeff u₁ _ ^ 2)]

theorem Valid.log_control {X : Flow} (h : X.Valid T) (hp : 1 ≤ p) (hr : 0 < r)
    (hu : X.Unbounded T) (hw : X.LogWeighted p r) : X.LogControl T p r := by
  have hm := h.mode_bound
  have hs : (1:ℝ) < 2 := by norm_num
  obtain ⟨hv,hv'⟩ := Bootstrap.powers hs
  obtain ⟨A,_,ha⟩ := h.split hs zero_lt_one (hw.gevrey hp hr)
    zero_lt_one (by norm_num)
  have hb (t) (ht : t ∈ Ico 0 T) :
      X.M2 t ≤ X.E * ((|X.b 0| + X.F t)/1)^(1 + 1 / exponent 2 : ℝ) + A :=
    ha _ _ (add_nonneg (abs_nonneg _) (h.F_nonneg ht)) ht (fun n => hm.coarse n t ht)
  have hf := Bootstrap.divergence h hu hv zero_lt_one hb
  have hq := Bootstrap.sharp_ratio hf (Bootstrap.endpoint h hm hv hv' zero_lt_one hf hb)
  refine ⟨hf, fun c hc => ?_⟩
  obtain ⟨d,hd,hdr,hcut⟩ := log_cutoff hf hq hp hr (h.E_pos hu) hc
  obtain ⟨B,_,hsplit⟩ := h.log_split hp hd (hw.absorb hp hdr)
  filter_upwards [Ico_mem_nhdsLT h.positive,hcut B] with t ht hN
  obtain ⟨N,hN,hN',hQ,hle⟩ := hN
  apply le_trans _ hle
  apply hsplit _ _ _ hN hN' hQ ht
  intro n
  rw [div_div]
  exact hm.sharp n t ht

end Flow

/-- The integral lower limit and a lower bound on the upper limit for
the logarithm of M. Both use the physical spectral radius. -/
theorem log_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hp : 1 < p) (hr : 0 < r) (hw : PhiData p r u₀ u₁) (hm : unbounded T u) :
    let E := doubledEnergy u 0
    0 < logThreshold E p r ∧ 0 < logPoint E p r ∧
    Tendsto (I T u) (𝓝[>] (0:ℝ)) atTop ∧
    (∀ b : ℝ, b < logThreshold E p r →
      ∀ᶠ h in 𝓝[>] (0:ℝ), b ≤ h * (log (I T u h))^(p-1)) ∧
    (∀ b : ℝ, b < logPoint E p r →
      ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ (1/(p-1) : ℝ) * log (M u (T-h))) := by
  let X := Flow.physical T u
  have hv : X.Valid T := valid hu hT
  have he := hv.E_pos hm
  have hg := hv.log_control hp.le hr hm ((Flow.physical_log_iff hu).mpr hw)
  have hi := hv.log_integral hp hr he hg
  have hl := hv.log_point hp hr he hg.1 hi
  have hpos := sub_pos.mpr hp
  refine ⟨?_,?_,?_,fun b hb => ?_,fun b hb => ?_⟩
  · change 0 < logThreshold X.E p r
    unfold logThreshold
    positivity
  · change 0 < logPoint X.E p r
    unfold logPoint
    positivity
  · exact tendsto_atTop.mpr fun z => Flow.remaining_eventually (T := T)
      (P := fun _ t => z ≤ X.F t) (tendsto_atTop.mp hg.1 z)
  · exact Flow.remaining_eventually (T := T)
      (P := fun h t => b ≤ h * (log (X.F t))^(p-1)) (hi b hb)
  · exact Flow.remaining_frequently (T := T)
      (P := fun h t => b < h ^ (1/(p-1) : ℝ) * log (X.M t)) (hl b hb)

/-- The borderline weight itself already rules out finite-time
unboundedness of M. This includes every stronger logarithmic weight. -/
theorem log_bounded (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hp : p ≤ 1) (hr : 0 < r) (hw : PhiData p r u₀ u₁) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C := by
  by_contra! hm
  have h₁ : PhiData 1 r u₀ u₁ := by
    rcases hp.eq_or_lt with rfl | ht
    · exact hw
    · exact hw.of_lt hr ht hr
  have hv := valid hu hT
  exact hv.exclude_one hr (hv.E_pos hm)
    (hv.log_control le_rfl hr hm ((Flow.physical_log_iff hu).mpr h₁))

theorem analytic_bounded (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : GevreyData 1 r u₀ u₁) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C :=
  log_bounded hu hT zero_le_one hr (phiData_zero_iff.mpr hw)

theorem unbounded_of_breakdown (h : SmoothBreakdown T u₀ u₁ u) : unbounded T u := by
  have hd := h.diverges (1/2) (by norm_num)
  have hM : Tendsto (massSq u) (𝓝[<] T) atTop := by
    unfold massSq
    simpa only [show (1:ℝ)/2 + 1/2 = 1 by norm_num,
      add_comm (normSq 1 _)] using hd
  intro c
  obtain ⟨t,ht,hc⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT h.positive)).and
    (hM.eventually (eventually_gt_atTop (c^2)))).exists
  exact ⟨t,ht,(le_abs_self c).trans_lt (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hc)⟩

#print axioms Flow.Valid.log_control
#print axioms log_growth
#print axioms log_bounded
#print axioms analytic_bounded
#print axioms unbounded_of_breakdown

end Kirchhoff.Necessary
