module

public import Weights.DomainChartReference
public import Weights.DomainLocalCutoff

/-!
# Pointwise identification of the chart operator

A weak graph identity is tested first against local cutoffs of the smooth
input, then against positive bumps. Only continuity of the proposed image
is needed.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Metric Function
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
  {e : OpenPartialHomeomorph M (Space d)}
  {U : Set (Space d)} {x : Space d}

private theorem le_of_chart_integrals {u v : Lp ℝ 2 (chartMeasure e ν)}
    {F H : Space d → ℝ} (hF : ∀ᵐ y ∂chartMeasure e ν, y ∈ U → F y = u y)
    (hH : ∀ᵐ y ∂chartMeasure e ν, y ∈ U → H y = v y)
    (hf : ContinuousAt F x) (hh : ContinuousAt H x)
    (hx : U ∈ 𝓝 x) (hi : U ⊆ e.target)
    (he : ∀ ψ : Test e.target, tsupport ψ.f ⊆ U →
      (∫ y, ψ.f y * u y ∂chartMeasure e ν) = ∫ y, ψ.f y * v y ∂chartMeasure e ν) :
    F x ≤ H x := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ H y < F y := by
    filter_upwards [hx, hh.eventually (Iio_mem_nhds hc), hf.eventually (Ioi_mem_nhds hc')]
      with y hy h₁ h₂
    exact ⟨hy,lt_trans h₁ h₂⟩
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  let χ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hχ : tsupport (⇑χ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact fun y hy => (hball hy).1
  let ψ : Test e.target := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ.trans hi⟩
  have hm := memLp_chartMeasure e ν ψ.smooth.continuous χ.hasCompactSupport (hχ.trans hi) 2
  have hle : (fun y => χ y * v y) ≤ᵐ[chartMeasure e ν] fun y => χ y * u y := by
    filter_upwards [hF,hH] with y hy hy'
    by_cases hys : y ∈ tsupport (⇑χ)
    · have hmem := hχ hys
      rw [χ.tsupport_eq] at hys
      rw [← hy hmem, ← hy' hmem]
      exact mul_le_mul_of_nonneg_left (hball hys).2.le χ.nonneg
    · rw [image_eq_zero_of_notMem_tsupport hys, zero_mul, zero_mul]
  have heq := (integral_eq_iff_of_ae_le (hm.integrable_mul (Lp.memLp v))
    (hm.integrable_mul (Lp.memLp u)) hle).mp (he ψ hχ).symm
  have hzero : ∀ᵐ y ∂chartMeasure e ν, y ∉ ball x χ.rIn := by
    filter_upwards [hF,hH,heq] with y hy hy' hxy hyb
    have hs := ball_subset_closedBall hyb
    have hs' := hball (closedBall_subset_closedBall χ.rIn_lt_rOut.le hs)
    change χ y * v y = χ y * u y at hxy
    rw [χ.one_of_mem_closedBall hs, one_mul, one_mul, ← hy hs'.1, ← hy' hs'.1] at hxy
    exact hs'.2.ne hxy
  have hpos := chartMeasure_pos e ν (ball x χ.rIn) isOpen_ball
    (nonempty_ball.mpr χ.rIn_pos) (fun y hy =>
      hi (hball (closedBall_subset_closedBall χ.rIn_lt_rOut.le (ball_subset_closedBall hy))).1)
  exact hpos.ne' (by simpa only [ae_iff, not_not, ofPred_mem_eq] using hzero)

variable {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}

omit [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] in
theorem chart_distribution (hA : IsSelfAdjoint A) (hL : ExtendsExpression A e G b)
    {u v : Lp ℝ 2 ν} (hu : (u,v) ∈ A.graph) (ψ : Test e.target) :
    (∫ y, ψ.f y * restrictData e ν v y ∂chartMeasure e ν) =
      ∫ y, expression G b ψ.f y * restrictData e ν u y ∂chartMeasure e ν := by
  obtain ⟨w,z,hw,hz,h⟩ := hL ψ
  exact (inner_extend e v w hw).symm.trans ((graph_symmetry hA hu h).trans
    (inner_extend e u z hz))

theorem pointwise_expression (hA : IsSelfAdjoint A) (hL : ExtendsExpression A e G b)
    (hg : ContDiffOn ℝ ∞ G e.target) (hb : ContDiffOn ℝ ∞ b e.target)
    {u v : Lp ℝ 2 ν} (hu : (u,v) ∈ A.graph)
    (ho : IsOpen U) (hi : U ⊆ e.target) {F H : Space d → ℝ}
    (hF : ∀ᵐ y ∂chartMeasure e ν, y ∈ U → F y = restrictData e ν u y)
    (hH : ∀ᵐ y ∂chartMeasure e ν, y ∈ U → H y = restrictData e ν v y)
    (hf : ContDiffOn ℝ ∞ F U) (hh : ContinuousOn H U) (hx : x ∈ U) :
    expression G b F x = H x := by
  obtain ⟨φ,hφ⟩ := exists_local_test ho hf hx
  let ψ : Test e.target := ⟨φ.f,φ.smooth,φ.compact,φ.inside.trans hi⟩
  obtain ⟨w,z,hw,hz,h⟩ := hL ψ
  let W := U ∩ {y | φ.f y = F y}
  have hx' : W ∈ 𝓝 x := inter_mem (ho.mem_nhds hx) hφ
  have hi' : W ⊆ e.target := inter_subset_left.trans hi
  have he (θ : Test e.target) (hθ : tsupport θ.f ⊆ W) :
      (∫ y, θ.f y * restrictData e ν z y ∂chartMeasure e ν) =
        ∫ y, θ.f y * restrictData e ν v y ∂chartMeasure e ν := by
    rw [chart_distribution hA hL h θ, chart_distribution hA hL hu θ]
    apply integral_congr_ae
    filter_upwards [hF,restrictData_extend hw] with y hy hy'
    by_cases hys : y ∈ tsupport (expression G b θ.f)
    · have hmem := hθ (expression_support G b θ.f hys)
      exact congrArg (expression G b θ.f y * ·)
        (hy'.trans ((show φ.f y = F y from hmem.2).trans (hy hmem.1)))
    · rw [image_eq_zero_of_notMem_tsupport hys, zero_mul, zero_mul]
  have h₁ : ∀ᵐ y ∂chartMeasure e ν, y ∈ W →
      expression G b ψ.f y = restrictData e ν z y :=
    (restrictData_extend hz).symm.mono (fun _ hy _ => hy)
  have h₂ : ∀ᵐ y ∂chartMeasure e ν, y ∈ W → H y = restrictData e ν v y :=
    hH.mono (fun _ hy hy' => hy hy'.1)
  have hc₁ := (smooth_expression e.open_target hg hb ψ).continuous.continuousAt (x := x)
  have hc₂ := hh.continuousAt (ho.mem_nhds hx)
  rw [← expression_congr hφ]
  exact le_antisymm (le_of_chart_integrals h₁ h₂ hc₁ hc₂ hx' hi' he)
    (le_of_chart_integrals h₂ h₁ hc₂ hc₁ hx' hi' (fun θ hθ => (he θ hθ).symm))

end Kirchhoff.Weights.Domains.Chart
