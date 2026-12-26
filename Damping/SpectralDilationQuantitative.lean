module

public import Damping.SpectralDilationData
public import Damping.ClustersProjection

@[expose] public section

/-!
# Quantitative comparisons for spatial normalization

These auxiliary estimates retain the exact covering-scale powers from
the operator reduction. They apply also when an integral is infinite.
-/

noncomputable section
namespace Damping.Spectral.Dilation

open MeasureTheory Set Filter
open scoped ENNReal

variable {γ φ : ℝ → ℝ} {b : ℝ}

theorem criterion_le (hb : 0 < b) (hb' : b ≤ 1) (hγ : RegularDamping γ) (hφ : Weight φ) :
    Waits.criterion (drag b γ) (test b φ) ≤ ENNReal.ofReal b⁻¹ * Waits.criterion γ φ := by
  let f := fun x => ENNReal.ofReal ((1 + γ x) * (φ x + γ x) / x ^ 2)
  let g := fun x => ENNReal.ofReal ((1 + drag b γ x) * (test b φ x + drag b γ x) / x ^ 2)
  let B := Ici (1:ℝ)
  have hg (x : ℝ) :
      B.indicator g x ≤ ENNReal.ofReal ((b^2)⁻¹) * B.indicator f (x/b) := by
    by_cases hx : x ∈ B
    · have hx' := one_le_div hb hb' hx
      have hv := hγ.2.1 _ (zero_le_one.trans hx')
      have hw := hφ.2 _ hx'
      have hk := mul_le_of_le_one_left hv hb'
      have hxpos := zero_lt_one.trans_le (show 1 ≤ x from hx)
      rw [indicator_of_mem hx,indicator_of_mem (show x/b ∈ B from hx')]
      dsimp only [g,f,drag,test]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (div_le_div_of_nonneg_right
        (mul_le_mul (add_le_add le_rfl hk) (add_le_add le_rfl hk)
          (by positivity) (by positivity)) (sq_nonneg x)).trans_eq ?_
      field_simp
    rw [indicator_of_notMem hx]
    exact bot_le
  have hv : Measure.map (fun x => x / b) volume = ENNReal.ofReal b • volume := by
    simp only [div_eq_mul_inv,Real.map_volume_mul_right (inv_ne_zero hb.ne'),inv_inv,abs_of_pos hb]
  change (∫⁻ x in B, g x) ≤ ENNReal.ofReal b⁻¹ * ∫⁻ x in B, f x
  rw [← lintegral_indicator measurableSet_Ici,← lintegral_indicator measurableSet_Ici]
  refine (lintegral_mono hg).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← (embedding hb).lintegral_map (B.indicator f),hv,lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity),show (b^2)⁻¹*b = b⁻¹ by field_simp]

theorem moment_le {μ : Measure ℝ} (hb : 0 < b) (hp : ∀ᵐ x ∂μ, 1 ≤ x)
    (φ : ℝ → ℝ) (Θ q : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (Θ * φ x) * x ^ q) ∂μ.map (fun z => z / b)) ≤
      ENNReal.ofReal (b⁻¹ ^ q) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (Θ * test b φ x) * x ^ q) ∂μ := by
  rw [(embedding hb).lintegral_map,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hp] with x hx
  rw [Real.inv_rpow hb.le,← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_pos_of_pos hb q).le),
    Real.div_rpow (zero_le_one.trans hx) hb.le,test,div_eq_mul_inv (x ^ q),← mul_assoc,
    mul_comm _ ((b ^ q)⁻¹)]

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

theorem pushed_support (hb : 0 < b) (hw : Measurable ω) {x : H}
    (hx : ∀ᵐ t ∂scalarMeasure U (fun y => b * ω y) x, 1 ≤ t) :
    ∀ᵐ t ∂scalarMeasure U ω x, b⁻¹ ≤ t := by
  rw [spectral_map hb hw,(embedding hb).ae_map_iff]
  exact hx.mono fun t ht => by rw [← one_div]; exact div_le_div_of_nonneg_right ht hb.le

theorem projection_preimage (hb : 0 < b) (hw : Measurable ω)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Clusters.projection U ω hw B =
      Clusters.projection U (fun y => b * ω y) (measurable_const.mul hw)
        ((fun x => x / b) ⁻¹' B) := by
  have he : (fun y => b * ω y) ⁻¹' ((fun x => x / b) ⁻¹' B) = ω ⁻¹' B := by
    ext y
    simp only [mem_preimage,mul_div_cancel_left₀ _ hb.ne']
  apply ContinuousLinearMap.ext
  intro x
  apply U.injective
  apply Lp.ext
  have h' := Clusters.projection_ae U (fun y => b * ω y) (measurable_const.mul hw)
    ((embedding hb).measurable hB) x
  rw [he] at h'
  exact (Clusters.projection_ae U ω hw hB x).trans h'.symm

end Damping.Spectral.Dilation
