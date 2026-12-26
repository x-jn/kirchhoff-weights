module

public import Damping.SpectralDilation
public import Damping.CyclicMultiplier

@[expose] public section

/-!
# Initial spectral data under spatial dilation

The displacement is multiplied by b and the velocity is unchanged.
The polynomial exponent and the weight parameter are both arbitrary.
The pullback uses a measurable embedding, which avoids any additional
measurability assumption on the weight outside its prescribed ray.
-/

noncomputable section
namespace Damping.Spectral.Dilation
open MeasureTheory Filter Set
open scoped ENNReal

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    {A B : H →ₗ.[ℝ] H} {b : ℝ} {φ : ℝ → ℝ}

theorem embedding (hb : 0 < b) : MeasurableEmbedding (fun x : ℝ => x / b) :=
  (continuous_id.div_const b).measurableEmbedding fun _ _ h =>
    (div_left_inj₀ hb.ne').mp h

theorem spectral_map (hb : 0 < b) (hw : Measurable ω) (x : H) :
    scalarMeasure U ω x =
      (scalarMeasure U (fun y => b * ω y) x).map (fun z => z / b) := by
  rw [scalarMeasure,scalarMeasure,Measure.map_map (embedding hb).measurable
    (show Measurable (fun y => b * ω y) from measurable_const.mul hw)]
  simp only [Function.comp_def,mul_div_cancel_left₀ _ hb.ne']

theorem displacement_measure (hw : Measurable ω) (x : H) :
    scalarMeasure U ω (b • x) = ENNReal.ofReal (b ^ 2) • scalarMeasure U ω x := by
  have hm : Multiplies U (fun _ => b) x (b • x) := by
    rw [Multiplies,map_smul]
    exact Lp.coeFn_smul b (U x)
  rw [scalarMeasure_multiplies (f := fun _ => b) hw measurable_const hm,withDensity_const]

theorem displacement_le (hb : 0 < b) (hb' : b ≤ 1) (hw : Measurable ω) (x : H) :
    scalarMeasure U ω (b • x) ≤ scalarMeasure U ω x := by
  rw [displacement_measure hw]
  have hc : ENNReal.ofReal (b ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hb.le hb')
  intro s
  rw [smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left (by exact bot_le) hc

theorem moment {μ : Measure ℝ} (hb : 0 < b) (hp : ∀ᵐ x ∂μ, 1 ≤ x) {Θ q : ℝ}
    (hi : (∫⁻ x, ENNReal.ofReal (Real.exp (Θ * test b φ x) * x ^ q) ∂μ) < ⊤) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (Θ * φ x) * x ^ q)
      ∂μ.map (fun z => z / b)) < ⊤ := by
  rw [(embedding hb).lintegral_map]
  have he : (fun x => ENNReal.ofReal (Real.exp (Θ * φ (x/b)) * (x/b) ^ q)) =ᵐ[μ]
      fun x => ENNReal.ofReal ((b ^ q)⁻¹) *
        ENNReal.ofReal (Real.exp (Θ * test b φ x) * x ^ q) := by
    filter_upwards [hp] with x hx
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_pos_of_pos hb q).le),
      Real.div_rpow (zero_le_one.trans hx) hb.le,test,div_eq_mul_inv (x ^ q),← mul_assoc,
      mul_comm _ ((b ^ q)⁻¹)]
  rw [lintegral_congr_ae he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

theorem initial_data [CompleteSpace H] (hb : 0 < b) (hb' : b ≤ 1)
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hB : IsSelfAdjoint B) (hm : Nonnegative B)
    (hU : Represents A U ω) (hV : Represents B U (fun y => b * ω y))
    {x v : H} (hp : ∀ᵐ t ∂intrinsicMeasure hB hm x, 1 ≤ t)
    (hq : ∀ᵐ t ∂intrinsicMeasure hB hm v, 1 ≤ t)
    (hd : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * test b φ w) * w ^ q)
        ∂(intrinsicMeasure hB hm x + intrinsicMeasure hB hm v)) < ⊤) :
    (∀ᵐ t ∂intrinsicMeasure hA hn (b • x), 1 ≤ t) ∧
    (∀ᵐ t ∂intrinsicMeasure hA hn v, 1 ≤ t) ∧
    ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hA hn (b • x) + intrinsicMeasure hA hn v)) < ⊤ := by
  simp only [hV.intrinsicMeasure_eq hB hm] at hp hq hd
  simp only [hU.intrinsicMeasure_eq hA hn]
  have hl := displacement_le (U := U) hb hb' hU.1 x
  refine ⟨ae_mono hl ?_,?_,?_⟩
  · change ∀ᵐ t ∂scalarMeasure U ω x, 1 ≤ t
    rw [spectral_map hb hU.1,(embedding hb).ae_map_iff]
    exact hp.mono fun _ ht => one_le_div hb hb' ht
  · rw [spectral_map hb hU.1,(embedding hb).ae_map_iff]
    exact hq.mono fun _ ht => one_le_div hb hb' ht
  intro Θ hΘ q hq'
  refine lt_of_le_of_lt (lintegral_mono' (add_le_add_left hl _) le_rfl) ?_
  rw [spectral_map hb hU.1 x,spectral_map hb hU.1 v,
    ← Measure.map_add _ _ (embedding hb).measurable]
  exact moment hb (ae_add_measure_iff.mpr ⟨hp,hq⟩) (hd Θ hΘ q hq')

end Damping.Spectral.Dilation
