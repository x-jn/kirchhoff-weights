module

public import Damping.CyclicIntrinsic

@[expose] public section

/-!
# Intrinsic measures under Borel multipliers

An unbounded multiplier is evaluated on its graph. Its square is exactly
the density of the new frequency measure relative to the old one. No
boundedness or extra integrability assumptions are needed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ}
  {A : H →ₗ.[𝕜] H} {f : ℝ → ℝ} {x z : H}

theorem scalarMeasure_multiplies (hω : Measurable ω) (hf : Measurable f)
    (hm : Multiplies U (fun y => f (ω y)) x z) :
    scalarMeasure U ω z =
      (scalarMeasure U ω x).withDensity (fun t => ENNReal.ofReal (f t ^ 2)) := by
  ext B hB
  let F := fun t => ENNReal.ofReal (f t ^ 2)
  have hF : Measurable F := (hf.pow_const 2).ennreal_ofReal
  rw [withDensity_apply _ hB, ← lintegral_indicator hB,
    scalarMeasure_lintegral U ω x hω (hF.indicator hB),
    scalarMeasure, Measure.map_apply hω hB, withDensity_apply _ (hω hB),
    ← lintegral_indicator (hω hB)]
  apply lintegral_congr_ae
  filter_upwards [hm] with y hy
  by_cases hb : ω y ∈ B
  · rw [indicator_of_mem (show y ∈ ω ⁻¹' B from hb), indicator_of_mem hb,
      hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm (f _ ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _)]
  · simp [hb]

variable [CompleteSpace H]

theorem Represents.intrinsicMeasure_multiplies (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (hf : Measurable f)
    (hm : Multiplies U (fun y => f (ω y)) x z) :
    intrinsicMeasure hA h z =
      (intrinsicMeasure hA h x).withDensity (fun t => ENNReal.ofReal (f t ^ 2)) := by
  rw [hU.intrinsicMeasure_eq hA h x, hU.intrinsicMeasure_eq hA h z]
  exact scalarMeasure_multiplies hU.1 hf hm

theorem Represents.intrinsicMeasure_norm (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (hf : Measurable f)
    (hm : Multiplies U (fun y => f (ω y)) x z) :
    ENNReal.ofReal (‖z‖ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂intrinsicMeasure hA h x := by
  rw [← intrinsicMeasure_univ hA h z, hU.intrinsicMeasure_multiplies hA h hf hm,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Testing a vector's scalar measure ignores precisely those coordinates
where the vector vanishes, even when the ambient control is not σ-finite. -/
theorem Represents.ae_intrinsicMeasure_iff (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H)
    {p : ℝ → Prop} (hp : MeasurableSet {t | p t}) :
    (∀ᵐ t ∂intrinsicMeasure hA h x, p t) ↔
      ∀ᵐ y ∂ν, U x y ≠ 0 → p (ω y) := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (‖U x y‖ ^ 2)) ν :=
    ((Lp.aestronglyMeasurable (U x)).norm.pow 2).aemeasurable.ennreal_ofReal
  have hn (z : 𝕜) : ENNReal.ofReal (‖z‖ ^ 2) ≠ 0 ↔ z ≠ 0 := by
    rw [← pos_iff_ne_zero, ENNReal.ofReal_pos, sq_pos_iff, norm_ne_zero_iff]
  rw [hU.intrinsicMeasure_eq, scalarMeasure, ae_map_iff hU.1.aemeasurable hp,
    ae_withDensity_iff' hm]
  simp only [hn]

/-- Two symbols have the same value at a given vector exactly when they
agree almost everywhere for that vector's intrinsic measure. -/
theorem Represents.multiplies_iff_ae (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hm : Multiplies U (fun y => f (ω y)) x z) :
    Multiplies U (fun y => g (ω y)) x z ↔ f =ᵐ[intrinsicMeasure hA h x] g := by
  have he := hU.ae_intrinsicMeasure_iff hA h x (p := fun t => f t = g t)
    (measurableSet_eq_fun hf hg)
  change _ ↔ ∀ᵐ t ∂intrinsicMeasure hA h x, f t = g t
  rw [he]
  constructor
  · intro hz
    filter_upwards [hm, hz] with y hy hy' hx
    have hzero : (f (ω y) - g (ω y)) • U x y = 0 := by
      rw [sub_smul, ← hy, ← hy', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hx)
  · intro hfg
    filter_upwards [hm, hfg] with y hy hy'
    by_cases hx : U x y = 0
    · simp only [hy, hx, smul_zero]
    · rw [hy, hy' hx]

end Damping.Spectral
