module

public import Weights.ChartMeasure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Riemannian volume from a chart cometric

Strict positivity of the quadratic form keeps the straight segment from
the identity to the cometric invertible. This proves positivity of its
determinant without choosing eigenvectors. Smoothness follows by expanding
the determinant in a fixed basis.

The measure has full support and is finite on compact sets whenever its
local expressions have continuous positive densities.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

section Density

open scoped ContDiff

variable {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}

/-- Local volume coefficient in terms of the inverse metric. -/
def density (G : Space d → Space d →L[ℝ] Space d) (x : Space d) : ℝ :=
  (Real.sqrt (LinearMap.det (G x).toLinearMap))⁻¹

theorem cometric_det_pos {A : Space d →L[ℝ] Space d}
    (hp : ∀ u, u ≠ 0 → 0 < ⟪A u,u⟫) : 0 < LinearMap.det A.toLinearMap := by
  let P := fun t : ℝ => (1-t) • ContinuousLinearMap.id ℝ (Space d) + t • A
  let F := fun t => LinearMap.det (P t).toLinearMap
  have hc : Continuous P :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf : Continuous F := ContinuousLinearMap.continuous_det.comp hc
  have h₀ : F 0 = 1 := by
    have he : (P 0).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro u
      change (1 - (0 : ℝ)) • u + (0 : ℝ) • A u = u
      rw [sub_zero, one_smul, zero_smul, add_zero]
    change LinearMap.det (P 0).toLinearMap = 1
    rw [he, LinearMap.det_id]
  have h₁ : F 1 = LinearMap.det A.toLinearMap := by
    have he : (P 1).toLinearMap = A.toLinearMap := by
      apply LinearMap.ext
      intro u
      change (1 - (1 : ℝ)) • u + (1 : ℝ) • A u = A u
      rw [sub_self, zero_smul, one_smul, zero_add]
    change LinearMap.det (P 1).toLinearMap = LinearMap.det A.toLinearMap
    rw [he]
  by_contra! hn
  have hz : 0 ∈ Icc (F 1) (F 0) := ⟨h₁.trans_le hn, zero_le_one.trans_eq h₀.symm⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hz
  change LinearMap.det (P t).toLinearMap = 0 at he
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp he
  refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
  change P t u = 0 at hu
  by_contra hne
  have hpos : 0 < ⟪P t u,u⟫ := by
    change 0 < ⟪(1-t) • u + t • A u,u⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ht.1.eq_or_lt with h|h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact real_inner_self_pos.mpr hne
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (real_inner_self_pos.mpr hne).le)
        (mul_pos h (hp _ hne))
  rw [hu, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

theorem cometric_det_smooth (hg : ContDiffOn ℝ ∞ G V) :
    ContDiffOn ℝ ∞ (fun x => LinearMap.det (G x).toLinearMap) V := by
  let b := Module.finBasis ℝ (Space d)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  refine contDiffOn_prod fun i _ => ?_
  exact (LinearMap.toContinuousLinearMap (b.coord (σ i))).contDiff.comp_contDiffOn
    (hg.clm_apply (contDiffOn_const (c := b i)))

theorem density_smooth (_ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (_hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫) :
    ContDiffOn ℝ ∞ (density G) V :=
  ((cometric_det_smooth hg).sqrt fun x hx => (cometric_det_pos (hp x hx)).ne').inv
    fun x hx => (Real.sqrt_pos.mpr (cometric_det_pos (hp x hx))).ne'

theorem density_pos (_ho : IsOpen V) (_hg : ContDiffOn ℝ ∞ G V)
    (_hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫) :
    ∀ x ∈ V, 0 < density G x :=
  fun x hx => inv_pos.mpr (Real.sqrt_pos.mpr (cometric_det_pos (hp x hx)))

end Density

section Volume

open scoped ENNReal

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {ν : Measure M} {e : OpenPartialHomeomorph M (Space d)} {w : Space d → ℝ}

/-- The coordinate volume and Lebesgue measure have the same null sets
inside a chart with strictly positive density. -/
theorem chart_volume_absolutelyContinuous (hc : ContinuousOn w e.target)
    (hp : ∀ y ∈ e.target, 0 < w y)
    (hν : (chartMeasure e ν).restrict e.target =
      (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal (w y))) :
    volume.restrict e.target ≪ (chartMeasure e ν).restrict e.target := by
  rw [hν]
  refine withDensity_absolutelyContinuous'
    (hc.aemeasurable e.open_target.measurableSet).ennreal_ofReal ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
  exact (ENNReal.ofReal_pos.mpr (hp _ hy)).ne'

/-- Finite mass on compact subsets strictly inside the chart. -/
theorem chart_volume_compact_lt_top (hc : ContinuousOn w e.target)
    (hν : (chartMeasure e ν).restrict e.target =
      (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal (w y)))
    {K : Set (Space d)} (hK : IsCompact K) (hi : K ⊆ e.target) :
    chartMeasure e ν K < ∞ := by
  rw [← Measure.restrict_eq_self _ hi, hν, withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict_of_subset hi]
  exact setLIntegral_lt_top_of_bddAbove hK.measure_lt_top.ne
    (hK.image_of_continuousOn (continuous_real_toNNReal.comp_continuousOn (hc.mono hi))).bddAbove

variable [BorelSpace M] [ChartedSpace (Space d) M] {ρ : M → Space d → ℝ}

/-- The given volume measure is positive on all nonempty open sets and
finite on compact sets. Both conclusions use only the preferred charts. -/
theorem volume_regular (hc : ∀ i, ContinuousOn (ρ i) (chartAt (Space d) i).target)
    (hp : ∀ i, ∀ y ∈ (chartAt (Space d) i).target, 0 < ρ i y)
    (hν : ∀ i, (chartMeasure (chartAt (Space d) i) ν).restrict (chartAt (Space d) i).target =
      (volume.restrict (chartAt (Space d) i).target).withDensity
        (fun y => ENNReal.ofReal (ρ i y))) :
    ν.IsOpenPosMeasure ∧ IsFiniteMeasureOnCompacts ν := by
  constructor
  · refine ⟨fun U hu hne hzero => ?_⟩
    obtain ⟨x,hx⟩ := hne
    let e := chartAt (Space d) x
    have hs : x ∈ e.source := mem_chart_source _ _
    let W := e.target ∩ e.symm ⁻¹' U
    have ho : IsOpen W := e.symm.isOpen_inter_preimage hu
    have hi : W ⊆ e.target := inter_subset_left
    have hw : W.Nonempty := ⟨e x,e.map_source hs,mem_preimage.mpr ((e.left_inv hs).symm ▸ hx)⟩
    have hz : (chartMeasure e ν).restrict e.target W = 0 := by
      rw [Measure.restrict_eq_self _ hi, chartMeasure_apply e ν ho.measurableSet]
      refine measure_mono_null ?_ hzero
      rintro z ⟨hzs,hzw⟩
      have h := (show e z ∈ W from hzw).2
      change e.symm (e z) ∈ U at h
      rwa [e.left_inv hzs] at h
    have h := chart_volume_absolutelyContinuous (hc x) (hp x) (hν x) hz
    rw [Measure.restrict_eq_self _ hi] at h
    exact ho.measure_ne_zero volume hw h
  · have : IsLocallyFiniteMeasure ν := by
      refine ⟨fun x => ?_⟩
      let e := chartAt (Space d) x
      have hs : x ∈ e.source := mem_chart_source _ _
      obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (e.open_target.mem_nhds (e.map_source hs))
      refine ⟨e.source ∩ e ⁻¹' closedBall (e x) r,
        inter_mem (e.open_source.mem_nhds hs)
          ((e.continuousAt hs).preimage_mem_nhds (closedBall_mem_nhds _ hr)), ?_⟩
      rw [← chartMeasure_apply e ν measurableSet_closedBall]
      exact chart_volume_compact_lt_top (hc x) (hν x) (isCompact_closedBall _ _) hi
    infer_instance

end Volume

end Kirchhoff.Weights.Domains.Chart
