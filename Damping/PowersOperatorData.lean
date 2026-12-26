module

public import Damping.CyclicPower
public import Damping.LogWeightsDomains

@[expose] public section

/-!
# Gevrey and power domains on the original Hilbert space

Every moment below uses the intrinsic frequency measure of the vector.
The space may be real or complex. No spectral gap is needed.
-/

noncomputable section

open Set MeasureTheory Real Filter

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
  {A : H →ₗ.[𝕜] H} {ω : Y → ℝ} {s r σ : ℝ} {x : H}

/-- Membership in the union over radii of the exponential domains. -/
def GevreyDomain (hA : IsSelfAdjoint A) (h : Nonnegative A) (s : ℝ) (x : H) : Prop :=
  ∃ r > (0 : ℝ),
    (∫⁻ t, ENNReal.ofReal (exp (2 * r * t^(1/s))) ∂intrinsicMeasure hA h x) < ⊤

theorem Represents.gevreyDomain_iff (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (s : ℝ) (x : H) :
    GevreyDomain hA h s x ↔
      ∃ r > (0 : ℝ), InDom U (fun y => exp (r * ω y ^ (1/s))) x := by
  rw [← show Powers.Gevrey ν ω s (U x) ↔ GevreyDomain hA h s x from
    hU.gevrey_iff_intrinsic hA h s x]
  exact exists_congr fun _ => and_congr_right fun _ => inDom_iff_memLp.symm

theorem GevreyDomain.inPower {hA : IsSelfAdjoint A} {h : Nonnegative A}
    (hx : GevreyDomain hA h s x) (hU : Represents A U ω)
    (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) : InPower U ω q x := by
  obtain ⟨r,hr,hi⟩ := hx
  obtain ⟨C,hC,hb⟩ := Powers.absorb_rpow
    (show (0:ℝ) ≤ 4*q by positivity) (one_div_pos.mpr hs) (show (0:ℝ) < 2*r by positivity)
  rw [hU.inPower_iff_moment hA h]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hi)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [intrinsicMeasure_nonneg_ae hA h x] with t ht
  exact (ENNReal.ofReal_le_ofReal (hb t ht)).trans_eq (ENNReal.ofReal_mul hC.le)

theorem supercritical_moment {μ : Measure ℝ}
    (hσ : σ ≤ 1/4) (hs : Powers.critical σ < s) (hr : 0 < r)
    (hm : (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (LogWeights.weight σ x) * x) ∂μ) < ⊤) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (2*r*x^(1/s))) ∂μ) < ⊤ := by
  have hs' : 0 < s := lt_trans (one_div_pos.mpr (show 0 < 1-2*σ by linarith)) hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp (LogWeights.supercritical_eventually hσ hs hr)
  let C := exp (2*r*(max 1 R)^(1/s))
  have hC : 1 ≤ C := Real.one_le_exp (by positivity)
  have hC0 := zero_le_one.trans hC
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hm)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [← ENNReal.ofReal_mul hC0]
  apply ENNReal.ofReal_le_ofReal
  have hy0 := zero_le_one.trans (mem_Ici.mp hy)
  rcases le_total R y with h | h
  · exact ((Real.exp_le_exp.mpr (hR y h)).trans
      (le_mul_of_one_le_right (exp_pos _).le (mem_Ici.mp hy))).trans
        (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le hy0) hC)
  · have he : exp (2*r*y^(1/s)) ≤ C := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hy0 (h.trans (le_max_right _ _))
        (one_div_pos.mpr hs').le) (by positivity))
    exact he.trans (le_mul_of_one_le_right hC0
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (LogWeights.weight_nonneg hy)) hy))

/-- The common estimate with exponent and polynomial power both equal
to one gives every supercritical domain for the same vector. -/
theorem Represents.supercritical_domains (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (hσ : σ ≤ 1/4)
    (hm : (∫⁻ t in Ici (1:ℝ), ENNReal.ofReal (exp (LogWeights.weight σ t) * t)
      ∂intrinsicMeasure hA h x) < ⊤) :
    ∀ s r : ℝ, Powers.critical σ < s → 0 < r →
      InDom U (fun y => exp (r * ω y ^ (1/s))) x := by
  intro s r hs hr
  have hs' : 0 < s := lt_trans (one_div_pos.mpr (show 0 < 1-2*σ by linarith)) hs
  rw [inDom_iff_memLp,hU.memLp_exp_iff_high hA h hs' hr.le]
  exact supercritical_moment hσ hs hr hm

end Damping.Spectral
