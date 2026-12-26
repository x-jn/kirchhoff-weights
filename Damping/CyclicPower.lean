module

public import Damping.CyclicIntrinsic
public import Damping.PowersGevrey

@[expose] public section

/-!
# Fractional graph and Gevrey domains from intrinsic frequency moments

The full measure includes the kernel. In particular the exponent zero
reproduces the whole Hilbert space.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y}
  {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ} {A : H →ₗ.[𝕜] H}

theorem intrinsicMeasure_nonneg_ae (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    ∀ᵐ r ∂intrinsicMeasure hA h x, 0 ≤ r := by
  rw [ae_iff]
  simp only [not_le]
  exact intrinsicMeasure_nonneg_support hA h x

/-- For q ≥ 0 this is precisely the domain of A^q with r the frequency
of the square root. -/
theorem Represents.inPower_iff_moment (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (q : ℝ) (x : H) :
    InPower U ω q x ↔
      (∫⁻ r, ENNReal.ofReal (r ^ (4 * q)) ∂intrinsicMeasure hA h x) < ⊤ := by
  rw [hU.inPower_iff_intrinsicMeasure hA h]
  have he : (∫⁻ r, ENNReal.ofReal ((r ^ (2 * q)) ^ 2) ∂intrinsicMeasure hA h x) =
      ∫⁻ r, ENNReal.ofReal (r ^ (4 * q)) ∂intrinsicMeasure hA h x := by
    apply lintegral_congr_ae
    filter_upwards [intrinsicMeasure_nonneg_ae hA h x] with r hr
    rw [← Real.rpow_mul_natCast hr, show 2 * q * (↑(2 : ℕ) : ℝ) = 4 * q by ring]
  rw [he]

theorem Represents.localDomain_iff_intrinsic (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x z : H) :
    Local.InDomain ν ω (U x) (U z) ↔
      (∫⁻ r, ENNReal.ofReal (r ^ 3) ∂intrinsicMeasure hA h x) < ⊤ ∧
      (∫⁻ r, ENNReal.ofReal r ∂intrinsicMeasure hA h z) < ⊤ := by
  rw [hU.domain_iff, hU.inPower_iff_moment hA h, hU.inPower_iff_moment hA h,
    show (4 : ℝ) * (3/4) = ↑(3 : ℕ) by norm_num, show (4 : ℝ) * (1/4) = 1 by norm_num]
  simp only [Real.rpow_natCast, Real.rpow_one]

/-- The domain of exp(r A^(1/(2s))) at exactly the specified order and
radius. The square in the L² norm produces the factor 2 in the moment. -/
theorem Represents.memLp_exp_iff_intrinsic (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (s r : ℝ) (x : H) :
    MemLp (fun y => Real.exp (r * ω y ^ (1/s)) • U x y) 2 ν ↔
      (∫⁻ t, ENNReal.ofReal (Real.exp (2*r*t^(1/s))) ∂intrinsicMeasure hA h x) < ⊤ := by
  have hp : Measurable (fun t : ℝ => t ^ (1/s)) := measurable_id.pow_const (1/s)
  have hm : Measurable (fun t : ℝ => Real.exp (r * t ^ (1/s))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hp)
  have he := hU.inDom_iff_intrinsicMeasure hA h hm x
  rw [inDom_iff_memLp] at he
  simp only [sq (Real.exp _), ← Real.exp_add, ← two_mul, mul_assoc] at he ⊢
  exact he

theorem Represents.gevrey_iff_intrinsic (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (s : ℝ) (x : H) :
    Powers.Gevrey ν ω s (U x) ↔ ∃ r > (0 : ℝ),
      (∫⁻ t, ENNReal.ofReal (Real.exp (2*r*t^(1/s))) ∂intrinsicMeasure hA h x) < ⊤ :=
  exists_congr fun r => and_congr_right fun _ => hU.memLp_exp_iff_intrinsic hA h s r x

/-- For positive orders and radii it is enough to verify the moment on
[1,∞). The estimate on its complement uses finiteness of the full scalar
measure and does not require a gap. -/
theorem Represents.memLp_exp_iff_high (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (x : H) :
    MemLp (fun y => Real.exp (r * ω y ^ (1/s)) • U x y) 2 ν ↔
      (∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (2*r*t^(1/s)))
        ∂intrinsicMeasure hA h x) < ⊤ := by
  rw [hU.memLp_exp_iff_intrinsic hA h,
    ← lintegral_add_compl _ (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici),
    ENNReal.add_lt_top]
  apply and_iff_left
  have hc : (∫⁻ _ in (Ici (1 : ℝ))ᶜ, ENNReal.ofReal (Real.exp (2*r))
      ∂intrinsicMeasure hA h x) < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hc
  filter_upwards [ae_restrict_of_ae (intrinsicMeasure_nonneg_ae hA h x),
    ae_restrict_mem measurableSet_Ici.compl] with t ht ht'
  have ht₁ : t ≤ 1 := le_of_not_ge ht'
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (mul_nonneg zero_le_two hr) (Real.rpow_le_one ht ht₁ (one_div_pos.mpr hs).le)))

end Damping.Spectral
