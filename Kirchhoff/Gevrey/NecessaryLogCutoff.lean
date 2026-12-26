module

public import Kirchhoff.Gevrey.NecessaryLogDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Logarithmic cutoff at the physical frequency

The cutoff can be chosen without inverting the weight. Its square is a
fixed multiple of F times a power of log F. The limit of log(e+N)/log F
is one half, which gives the factor 2^p in the differential inequality.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter Kirchhoff.Gevrey.Scale
open scoped Topology

variable {T p r : ℝ}

private theorem choose_cutoff {E c : ℝ} (hr : 0 < r) (he : 0 < E)
    (hc : logCoefficient E p r < c) :
    ∃ d : ℝ, 0 < d ∧ d < 2*r ∧ ∃ u : ℝ, 0 < u ∧ E*u < c ∧
      1/2 * (1/2:ℝ)^p < d * u := by
  have hh : (1/2:ℝ)^p / (4*r) < c/E := by
    rw [lt_div_iff₀ he]
    apply lt_of_eq_of_lt _ hc
    unfold logCoefficient
    rw [Real.rpow_add (by norm_num), Real.rpow_two, one_div,
      Real.inv_rpow (by norm_num)]
    field_simp
    ring
  obtain ⟨u, hu, hu'⟩ := exists_between hh
  have hu₀ : 0 < u := lt_trans (by positivity) hu
  have hd : 1/2 * (1/2:ℝ)^p / u < 2*r := by
    apply (div_lt_iff₀ hu₀).mpr
    linarith only [(div_lt_iff₀ (by positivity : 0 < 4*r)).mp hu]
  obtain ⟨d, hd, hdr⟩ := exists_between hd
  exact ⟨d, lt_trans (by positivity) hd, hdr, u, hu₀,
    by rw [mul_comm]; exact (lt_div_iff₀ he).mp hu', (div_lt_iff₀ hu₀).mp hd⟩

private theorem log_ratio {F : ℝ → ℝ} {u : ℝ} (hf : Tendsto F (𝓝[<] T) atTop)
    (hu : 0 < u) (hN : Tendsto (fun t => √(u * F t * (log (F t))^p)) (𝓝[<] T) atTop) :
    Tendsto (fun t => log (exp 1 + √(u * F t * (log (F t))^p)) / log (F t))
      (𝓝[<] T) (𝓝 (1/2)) := by
  let N (t : ℝ) := √(u * F t * (log (F t))^p)
  have hL : Tendsto (fun t => log (F t)) (𝓝[<] T) atTop := Real.tendsto_log_atTop.comp hf
  have hsmall : Tendsto (fun t => log (log (F t)) / log (F t)) (𝓝[<] T) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hbase : Tendsto (fun t => log (N t) / log (F t)) (𝓝[<] T) (𝓝 (1/2)) := by
    have h := (((hL.const_div_atTop (log u)).add_const 1).add (hsmall.const_mul p)).div_const 2
    rw [zero_add, mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_gt_atTop 0)] with t ht hlt
    unfold N
    rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul hu.ne' ht.ne', Real.log_rpow hlt]
    field_simp
  have hcorr : Tendsto (fun t => exp 1 / N t + 1) (𝓝[<] T) (𝓝 1) := by
    simpa only [zero_add] using (hN.const_div_atTop (exp 1)).add_const 1
  have h := ((hcorr.log one_ne_zero).div_atTop hL).add hbase
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with t ht
  change 0 < N t at ht
  change log (exp 1 / N t + 1) / log (F t) + log (N t) / log (F t) =
    log (exp 1 + N t) / log (F t)
  rw [← add_div, ← Real.log_mul (by positivity) ht.ne', add_mul, div_mul_cancel₀ _ ht.ne',
    one_mul]

/-- A single splitting parameter works for every bounded remainder. -/
theorem log_cutoff {F Q : ℝ → ℝ} (hf : Tendsto F (𝓝[<] T) atTop)
    (hq : Tendsto (fun t => Q t / F t) (𝓝[<] T) (𝓝 (1/2)))
    {E c : ℝ} (hp : 1 ≤ p) (hr : 0 < r) (he : 0 < E) (hc : logCoefficient E p r < c) :
    ∃ d : ℝ, 0 < d ∧ d < 2*r ∧ ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T,
      ∃ N : ℝ, 0 < N ∧ p ≤ 2 * log (exp 1 + N) ∧ Q t ≤ d * N * phi p N ∧
      E * N ^ 2 + B ≤ c * F t * (log (F t))^p := by
  obtain ⟨d, hd, hdr, u, hu, huc, hdu⟩ := choose_cutoff hr he hc
  let N (t : ℝ) := √(u * F t * (log (F t))^p)
  have hp' := zero_lt_one.trans_le hp
  have hL : Tendsto (fun t => log (F t)) (𝓝[<] T) atTop := Real.tendsto_log_atTop.comp hf
  have hW := hf.atTop_mul_atTop₀ ((tendsto_rpow_atTop hp').comp hL)
  have hN : Tendsto N (𝓝[<] T) atTop := by
    have h := Real.tendsto_sqrt_atTop.comp (hW.const_mul_atTop hu)
    simpa only [N, Function.comp_def, mul_assoc] using h
  have hln : Tendsto (fun t => log (exp 1 + N t)) (𝓝[<] T) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ hN)
  have hcut := (hq.mul ((log_ratio hf hu hN).rpow_const (Or.inr hp'.le))).eventually_lt_const hdu
  refine ⟨d, hd, hdr, fun B => ?_⟩
  have hB := (hW.const_div_atTop B).eventually_lt_const (sub_pos.mpr huc)
  filter_upwards [hf.eventually (eventually_gt_atTop 0), hL.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop 0), hln.eventually (eventually_gt_atTop p),
    hcut, hB] with t hft hlt hnt hnt' hcut' hB'
  have hs : N t ^ 2 = u * F t * (log (F t))^p := Real.sq_sqrt (by positivity)
  have hn := hp'.trans hnt'
  have hw : 0 < F t * (log (F t))^p := by positivity
  refine ⟨N t, hnt, by linarith only [hnt', hp'], ?_, ?_⟩
  · change Q t / F t * (log (exp 1 + N t) / log (F t))^p < d * u at hcut'
    rw [Real.div_rpow hn.le hlt.le, div_mul_div_comm] at hcut'
    rw [phi, ← mul_div_assoc, mul_assoc d, ← sq, hs,
      le_div_iff₀ (Real.rpow_pos_of_pos hn _)]
    exact ((div_lt_iff₀ hw).mp hcut').le.trans_eq (by ring)
  · rw [hs]
    linarith only [(div_lt_iff₀ hw).mp hB']

#print axioms log_cutoff

end Kirchhoff.Necessary.Flow
