module

public import Damping.CyclicMeasure
public import Damping.GlobalGraphSpace

@[expose] public section

/-!
# Real Borel multipliers and changes of spectral representation

Equality of scalar measures for every vector determines the action of
bounded real multipliers by real polarization. Normalizing two measurable
coefficients by a common positive factor allows unbounded linear
combinations, even when their summands are not separately in L².
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ}
    {ω : Y → ℝ} {ξ : Z → ℝ} {x y z : H} {f g : ℝ → ℝ}

/-- Equality for all vectors, including differences of vectors. -/
def SameMeasures (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ)
    (V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ) (ξ : Z → ℝ) : Prop :=
  ∀ x, scalarMeasure U ω x = scalarMeasure V ξ x

theorem SameMeasures.symm (h : SameMeasures U ω V ξ) : SameMeasures V ξ U ω :=
  fun x => (h x).symm

theorem SameMeasures.integral (h : SameMeasures U ω V ξ)
    (hω : Measurable ω) (hξ : Measurable ξ) (x : H) (hf : Measurable f) :
    (∫ y, ‖U x y‖ ^ 2 * f (ω y) ∂ν) = ∫ y, ‖V x y‖ ^ 2 * f (ξ y) ∂μ := by
  rw [← scalarMeasure_integral U ω x hω hf, ← scalarMeasure_integral V ξ x hξ hf, h x]

private theorem square_diff (z x : 𝕜) (c : ℝ) :
    ‖z - c • x‖ ^ 2 = ‖z‖ ^ 2 * (1-c) + ‖x‖ ^ 2 * (c*(c-1)) + ‖z-x‖ ^ 2 * c := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem residual (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (x z : H) (hω : Measurable ω)
    (hf : Measurable f) (hb : ∀ r, |f r| ≤ 1) :
    Integrable (fun y => ‖U z y - f (ω y) • U x y‖ ^ 2) ν ∧
    (∫ y, ‖U z y - f (ω y) • U x y‖ ^ 2 ∂ν) =
      (∫ t, 1 - f t ∂scalarMeasure U ω z) +
      (∫ t, f t * (f t - 1) ∂scalarMeasure U ω x) +
      (∫ t, f t ∂scalarMeasure U ω (z-x)) := by
  have hi (w : H) : Integrable (fun y => ‖U w y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have h₁ : Integrable (fun y => ‖U z y‖ ^ 2 * (1 - f (ω y))) ν := by
    refine (hi z).mul_bdd (c := 2)
      (measurable_const.sub (hf.comp hω)).aestronglyMeasurable (Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hb (ω y))).1,
      (abs_le.mp (hb (ω y))).2])
  have h₂ : Integrable (fun y => ‖U x y‖ ^ 2 * (f (ω y) * (f (ω y)-1))) ν := by
    refine (hi x).mul_bdd (c := 2)
      ((hf.comp hω).mul ((hf.comp hω).sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_mul]
    have he := abs_le.mp (hb (ω y))
    calc
      _ ≤ 1 * 2 := mul_le_mul (hb (ω y)) (abs_le.mpr (by constructor <;> linarith [he.1,he.2]))
        (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h₃ : Integrable (fun y => ‖U (z-x) y‖ ^ 2 * f (ω y)) ν :=
    (hi _).mul_bdd (c := 1) (hf.comp hω).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)
  have he : (fun y => ‖U z y - f (ω y) • U x y‖ ^ 2) =ᵐ[ν]
      (fun y => ‖U z y‖ ^ 2 * (1 - f (ω y)) + ‖U x y‖ ^ 2 * (f (ω y) * (f (ω y)-1)) +
        ‖U (z-x) y‖ ^ 2 * f (ω y)) := by
    filter_upwards [Lp.coeFn_sub (U z) (U x)] with y hy
    simp only [map_sub, hy, Pi.sub_apply, square_diff]
  refine ⟨((h₁.add h₂).add h₃).congr he.symm, ?_⟩
  have h₁₂ : Integrable (fun y => ‖U z y‖ ^ 2 * (1 - f (ω y)) +
      ‖U x y‖ ^ 2 * (f (ω y) * (f (ω y)-1))) ν := h₁.add h₂
  rw [integral_congr_ae he, integral_add h₁₂ h₃, integral_add h₁ h₂]
  have h₄ : Measurable (fun r => 1 - f r) := measurable_const.sub hf
  have h₅ : Measurable (fun r => f r * (f r - 1)) := hf.mul (hf.sub measurable_const)
  rw [scalarMeasure_integral U ω z hω h₄, scalarMeasure_integral U ω x hω h₅,
    scalarMeasure_integral U ω (z-x) hω hf]

theorem SameMeasures.bounded (h : SameMeasures U ω V ξ)
    (hω : Measurable ω) (hξ : Measurable ξ) (hf : Measurable f)
    (hb : ∀ r, |f r| ≤ 1) (hU : Multiplies U (f ∘ ω) x z) :
    Multiplies V (f ∘ ξ) x z := by
  obtain ⟨h₁,h₁'⟩ := residual U x z hω hf hb
  obtain ⟨h₂,h₂'⟩ := residual V x z hξ hf hb
  have he : (fun y => ‖U z y - f (ω y) • U x y‖ ^ 2) =ᵐ[ν] 0 := by
    filter_upwards [hU] with y hy
    simp [hy]
  have he' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h₁).2 he
  rw [h₁', h z, h x, h (z-x), ← h₂'] at he'
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h₂).1 he']
    with y hy
  simpa only [Function.comp_apply, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using hy

private theorem contraction (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (x : H)
    (hω : Measurable ω) (hf : Measurable f) (hb : ∀ r, |f r| ≤ 1) :
    InDom U (f ∘ ω) x := by
  apply inDom_iff_memLp.mpr
  refine (Lp.memLp (U x)).of_le
    ((hf.comp hω).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
  exact Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)


/-- Transfer a relation between three vectors without assuming either
of the two individual weighted summands belongs to the Hilbert space. -/
theorem SameMeasures.linear (h : SameMeasures U ω V ξ)
    (hω : Measurable ω) (hξ : Measurable ξ) (hf : Measurable f) (hg : Measurable g)
    (hU : ∀ᵐ u ∂ν, U z u = f (ω u) • U x u + g (ω u) • U y u) :
    ∀ᵐ v ∂μ, V z v = f (ξ v) • V x v + g (ξ v) • V y v := by
  let d (r : ℝ) := 1 + |f r| + |g r|
  have hd (r : ℝ) : 0 < d r := by unfold d; positivity
  let p (r : ℝ) := (d r)⁻¹
  have hp : Measurable p := ((measurable_const.add (continuous_abs.measurable.comp hf)).add (continuous_abs.measurable.comp hg)).inv
  have hpp (r : ℝ) : 0 < p r := inv_pos.mpr (hd r)
  have norm (r c : ℝ) (hc : |c| ≤ d r) : |p r * c| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hpp r)]
    exact (inv_mul_le_iff₀ (hd r)).2 (by rwa [mul_one])
  have hp₀ (r : ℝ) : |p r| ≤ 1 := by
    simpa only [mul_one] using norm r 1 (by
      unfold d
      rw [abs_one]
      linarith [abs_nonneg (f r), abs_nonneg (g r)])
  have hp₁ (r : ℝ) : |p r * f r| ≤ 1 :=
    norm r (f r) (by unfold d; linarith [abs_nonneg (g r)])
  have hp₂ (r : ℝ) : |p r * g r| ≤ 1 :=
    norm r (g r) (by unfold d; linarith [abs_nonneg (f r)])
  obtain ⟨a, ha⟩ := contraction U z hω hp hp₀
  obtain ⟨b, hb⟩ := contraction U x hω (hp.mul hf) hp₁
  obtain ⟨c, hc⟩ := contraction U y hω (hp.mul hg) hp₂
  have hab : a = b + c := by
    apply U.injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [ha,hb,hc,hU,Lp.coeFn_add (U b) (U c)] with u h₀ h₁ h₂ h₃ h₄
    simp only [h₀,h₄,Pi.add_apply,Pi.mul_apply,h₁,h₂,Function.comp_apply,h₃,smul_add,smul_smul]
  filter_upwards [h.bounded hω hξ hp hp₀ ha,h.bounded hω hξ (hp.mul hf) hp₁ hb,
    h.bounded hω hξ (hp.mul hg) hp₂ hc, Lp.coeFn_add (V b) (V c)] with v h₀ h₁ h₂ h₃
  apply smul_right_injective 𝕜 (hpp (ξ v)).ne'
  simp only [hab, map_add, h₃, Pi.add_apply, h₁, h₂, Function.comp_apply, Pi.mul_apply] at h₀
  simpa only [smul_add, smul_smul] using h₀.symm

theorem SameMeasures.multiplies (h : SameMeasures U ω V ξ)
    (hω : Measurable ω) (hξ : Measurable ξ) (hf : Measurable f)
    (hU : Multiplies U (f ∘ ω) x z) : Multiplies V (f ∘ ξ) x z := by
  have h' := h.linear (x := x) (y := x) (z := z) hω hξ hf
    (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) (by simpa [Multiplies] using hU)
  simpa [Multiplies] using h'

theorem SameMeasures.multiplies_iff (h : SameMeasures U ω V ξ)
    (hω : Measurable ω) (hξ : Measurable ξ) (hf : Measurable f) :
    Multiplies U (f ∘ ω) x z ↔ Multiplies V (f ∘ ξ) x z :=
  ⟨h.multiplies hω hξ hf, h.symm.multiplies hξ hω hf⟩

end Damping.Spectral
