module

public import Weights.DomainProfile
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Recovery by radial kernels on arbitrary open sets

The zero extension of the L² class is locally integrable on the entire
Euclidean space. A uniform bound on the rescaled profiles controls the
error by the Lebesgue differentiation average. The proof works for signed
profiles and for profiles with zero mass. It requires no boundary
regularity or volume bound on the open set.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)} {r : ℝ}

private theorem recovery_compact (θ : Profile) (hr : 0 < r) (x : Space d) :
    HasCompactSupport (kernel θ r x) :=
  (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) (kernel_support θ hr x)

/-- Translation and dilation leave the mass independent of center and radius. -/
theorem kernel_mass (θ : Profile) (hr : 0 < r) (x : Space d) :
    (∫ y, kernel θ r x y) = mass d θ := by
  let F := fun z : Space d => θ.f (‖z‖ ^ 2)
  have he (y : Space d) : θ.f (‖y - x‖ ^ 2 / r ^ 2) = F (r⁻¹ • (y - x)) := by
    simp only [F, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv,
      mul_comm]
  unfold kernel
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => F (r⁻¹ • y)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero d hr.ne')]
  rfl

/-- A nonnegative profile positive at the origin has strictly positive mass. -/
theorem mass_pos (d : ℕ) (θ : Profile) (hθ : ∀ s, 0 ≤ s → 0 ≤ θ.f s)
    (h0 : 0 < θ.f 0) : 0 < mass d θ := by
  rw [← kernel_mass θ zero_lt_one (0 : Space d)]
  have hc := (kernel_smooth θ 1 (0 : Space d)).continuous
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Space d)) hc
    (hc.integrable_of_hasCompactSupport (recovery_compact θ zero_lt_one _)) ?_ ?_
  · intro y
    exact mul_nonneg (by positivity) (hθ _ (by positivity))
  · simpa [kernel] using h0.ne'

private theorem recovery_bound (θ : Profile) :
    ∃ K : ℝ, ∀ r > 0, ∀ x y : Space d,
      |kernel θ r x y| ≤ K / volume.real (closedBall x r) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    θ.smooth.continuous.continuousOn
  have hb (s : ℝ) (hs : 0 ≤ s) : |θ.f s| ≤ max 0 B := by
    rcases le_total s 1 with h | h
    · rw [← Real.norm_eq_abs]
      exact (hB s ⟨hs, h⟩).trans (le_max_right _ _)
    · rw [θ.vanish s h, abs_zero]
      exact le_max_left _ _
  let V := volume.real (closedBall (0 : Space d) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  refine ⟨max 0 B * V, ?_⟩
  intro r hr x y
  have hv : volume.real (closedBall x r) = r ^ d * V := by
    rw [Measure.addHaar_real_closedBall' volume x hr.le, finrank_euclideanSpace_fin]
  rw [hv, mul_div_mul_right _ _ hV.ne', kernel, abs_mul,
    abs_of_pos (show 0 < (r ^ d)⁻¹ by positivity), div_eq_mul_inv (max 0 B) (r ^ d),
    mul_comm (max 0 B)]
  exact mul_le_mul_of_nonneg_left (hb _ (by positivity)) (by positivity)

private theorem recovery_error (θ : Profile) (x : Space d) {f : Space d → ℝ}
    (hf : LocallyIntegrable f volume) (hr : 0 < r) {K : ℝ}
    (hK : ∀ y, |kernel θ r x y| ≤ K / volume.real (closedBall x r)) :
    ‖(∫ y, kernel θ r x y * f y) - mass d θ * f x‖ ≤
      K * (⨍ y in closedBall x r, ‖f y - f x‖) := by
  have hc := (kernel_smooth θ r x).continuous
  have hk := recovery_compact θ hr x
  have hi : Integrable (fun y => kernel θ r x y * f y) volume :=
    hf.integrable_smul_left_of_hasCompactSupport hc hk
  have hj : Integrable (fun y => kernel θ r x y * f x) volume :=
    (hc.integrable_of_hasCompactSupport hk).mul_const _
  rw [← kernel_mass θ hr x, ← integral_mul_const, ← integral_sub hi hj]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hz : ∀ y ∉ closedBall x r, ‖kernel θ r x y * (f y - f x)‖ = 0 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [kernel_zero θ hr x y (le_of_not_ge hy), zero_mul, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, setAverage_eq, smul_eq_mul,
    ← mul_assoc, ← div_eq_mul_inv, ← integral_const_mul]
  have hfi := hf.integrableOn_isCompact (isCompact_closedBall x r)
  have hci := (locallyIntegrable_const (μ := volume) (f x)).integrableOn_isCompact
    (isCompact_closedBall x r)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((Integrable.sub hfi hci).norm.const_mul _) (Eventually.of_forall fun y => ?_)
  change ‖kernel θ r x y * (f y - f x)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)

private theorem recovery_tendsto_of_mean (θ : Profile) (x : Space d) {f : Space d → ℝ}
    (hf : LocallyIntegrable f volume)
    (hav : Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => ∫ y, kernel θ r x y * f y) (𝓝[>] 0)
      (𝓝 (mass d θ * f x)) := by
  obtain ⟨K, hK⟩ := recovery_bound (d := d) θ
  have hlim := hav.const_mul K
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact recovery_error θ x hf hr (hK r hr x)

/-- The exceptional set is independent of the profile. -/
theorem recovery_ae_tendsto {f : Space d → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, ∀ θ : Profile, Tendsto (fun r : ℝ => ∫ y, kernel θ r x y * f y)
      (𝓝[>] 0) (𝓝 (mass d θ * f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with x hx
  intro θ
  have hav : Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0) :=
    hx.comp (Besicovitch.tendsto_filterAt volume x)
  exact recovery_tendsto_of_mean θ x hf hav

/-- The integral over the open set is a full-space average after zero extension. -/
theorem recovery_zero_extension (θ : Profile) (ho : IsOpen Ω) (u : H Ω)
    (r : ℝ) (x : Space d) :
    average θ r x u = ∫ y, kernel θ r x y * Ω.indicator u y := by
  unfold average μ
  rw [← integral_indicator ho.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω <;> simp [hy]

/-- A common full-measure set for all profiles, including every
iterated radial primitive. -/
theorem average_ae_tendsto_all (ho : IsOpen Ω) (u : H Ω) :
    ∀ᵐ x ∂μ Ω, ∀ θ : Profile, Tendsto (fun r : ℝ => average θ r x u) (𝓝[>] 0)
      (𝓝 (mass d θ * u x)) := by
  have hu : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)
  have hf := hu.locallyIntegrable (by norm_num)
  filter_upwards [ae_restrict_of_ae (recovery_ae_tendsto hf),
    ae_restrict_mem ho.measurableSet] with x hx hxΩ
  intro θ
  simpa only [recovery_zero_extension θ ho u, indicator_of_mem hxΩ] using hx θ

/-- Recovery on the entire continuum of positive radii, for any real L² datum. -/
theorem average_ae_tendsto (θ : Profile) (ho : IsOpen Ω) (u : H Ω) :
    ∀ᵐ x ∂μ Ω, Tendsto (fun r : ℝ => average θ r x u) (𝓝[>] 0)
      (𝓝 (mass d θ * u x)) := by
  filter_upwards [average_ae_tendsto_all ho u] with x hx using hx θ

/-- The chosen smooth base yields an actual approximate identity. -/
theorem normalized_average_ae_tendsto (ho : IsOpen Ω) (u : H Ω) :
    ∀ᵐ x ∂μ Ω, Tendsto (fun r : ℝ => average base r x u / mass d base)
      (𝓝[>] 0) (𝓝 (u x)) := by
  have hm := mass_pos d base base_nonneg (by rw [base_zero]; exact zero_lt_one)
  filter_upwards [average_ae_tendsto base ho u] with x hx
  simpa only [mul_div_cancel_left₀ _ hm.ne'] using hx.div_const (mass d base)

/-- A pointwise limit computed by an interior regularity argument gives
a representative of the original L² class. -/
theorem ae_eq_of_average_tendsto (θ : Profile) (ho : IsOpen Ω) (u : H Ω)
    (hm : mass d θ ≠ 0) {F : Space d → ℝ}
    (hF : ∀ x ∈ Ω, Tendsto (fun r : ℝ => average θ r x u) (𝓝[>] 0)
      (𝓝 (mass d θ * F x))) : F =ᵐ[μ Ω] u := by
  filter_upwards [average_ae_tendsto θ ho u, ae_restrict_mem ho.measurableSet] with x hx hxΩ
  exact mul_left_cancel₀ hm (tendsto_nhds_unique (hF x hxΩ) hx)

private theorem recovery_mean_continuous {f : Space d → ℝ}
    (hf : LocallyIntegrable f volume) {x : Space d} (hc : ContinuousAt f x) :
    Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hi : IntegrableOn (fun y => ‖f y - f x‖) (closedBall x r) volume :=
    (Integrable.sub (hf.integrableOn_isCompact (isCompact_closedBall x r))
      ((locallyIntegrable_const (μ := volume) (f x)).integrableOn_isCompact
        (isCompact_closedBall x r))).norm
  have hp := (measure_closedBall_pos volume x hr.1).ne'
  obtain ⟨y, hy, hle⟩ := exists_setAverage_le hp measure_closedBall_lt_top.ne hi
  obtain ⟨z, _, hz⟩ := exists_le_setAverage hp measure_closedBall_lt_top.ne hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans hz)]
  apply hle.trans_lt
  simpa only [dist_eq_norm] using hclose ((mem_closedBall.mp hy).trans_lt hr.2)

/-- At any interior point of continuity of a representative, the limit
recovers its actual value, even if the L² representative differs there. -/
theorem average_tendsto_of_continuousAt (θ : Profile) (ho : IsOpen Ω) (u : H Ω)
    {F : Space d → ℝ} (hF : F =ᵐ[μ Ω] u) {x : Space d} (hx : x ∈ Ω)
    (hc : ContinuousAt F x) :
    Tendsto (fun r : ℝ => average θ r x u) (𝓝[>] 0) (𝓝 (mass d θ * F x)) := by
  have hu : MemLp (Ω.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr
      (MemLp.ae_eq hF.symm (Lp.memLp u))
  have hf := hu.locallyIntegrable (by norm_num)
  have hi : ContinuousAt (Ω.indicator F) x := by
    rw [ContinuousAt, indicator_of_mem hx]
    refine hc.tendsto.congr' ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (indicator_of_mem hy F).symm
  have hl := recovery_tendsto_of_mean θ x hf (recovery_mean_continuous hf hi)
  rw [indicator_of_mem hx] at hl
  refine hl.congr' (Eventually.of_forall fun r => ?_)
  change (∫ y, kernel θ r x y * Ω.indicator F y) = ∫ y, kernel θ r x y * u y ∂μ Ω
  unfold μ
  rw [← integral_indicator ho.measurableSet]
  have he := (ae_restrict_iff' ho.measurableSet).mp hF
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hs : y ∈ Ω
  · simp only [indicator_of_mem hs, hy hs]
  · simp [hs]

end Kirchhoff.Weights.Domains.Radial
