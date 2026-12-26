module

public import Weights.DomainManifoldLaplacian
public import Weights.DomainCompactPatch

/-!
# The graph on all compact smooth functions

The proof first extends the chart tests by finite localization. It
then identifies the ordinary expression in every chart by testing
again. Local cutoffs remove the compact-support hypothesis from
the transformation law for the scalar Laplacian.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M}
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]


/-- A chartwise identity for any smooth pair in the graph. -/
theorem laplacian_pointwise (hν : g.IsVolume ν) {b : Boundary}
    {u v : Lp ℝ 2 ν} (h : (u,v) ∈ (g.laplacian ν b).graph)
    {F H : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hH : Continuous H) (hu : F =ᵐ[ν] u) (hv : H =ᵐ[ν] v)
    (i : M) {x : Space d} (hx : x ∈ (coords d i).target) :
    g.negLap i F x = H ((coords d i).symm x) := by
  have := hν.regular.1
  exact pointwise_expression (laplacian_selfAdjoint hν b) (extends_expression hν b i)
    (g.smooth i) (g.smooth_drift i) h (coords d i).open_target Subset.rfl
    (ae_chart_of_ae hu _) (ae_chart_of_ae hv _)
    (smooth_inCoords hF _) (hH.comp_continuousOn (coords d i).symm.continuousOn) hx

/-- The graph contains all compactly supported smooth functions. -/
theorem laplacian_compact (hν : g.IsVolume ν) (b : Boundary)
    {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hc : HasCompactSupport F) :
    ∃ (u v : Lp ℝ 2 ν) (H : M → ℝ), F =ᵐ[ν] u ∧ H =ᵐ[ν] v ∧
      (u,v) ∈ (g.laplacian ν b).graph ∧
      ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ H ∧ HasCompactSupport H := by
  let P (f : M → ℝ) := ∃ (u v : Lp ℝ 2 ν) (H : M → ℝ), f =ᵐ[ν] u ∧ H =ᵐ[ν] v ∧
    (u,v) ∈ (g.laplacian ν b).graph ∧
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ H ∧ HasCompactSupport H
  refine compact_test_induction (d := d) P ?_ ?_ ?_ hF hc
  · exact ⟨0,0,0,(Lp.coeFn_zero _ _ _).symm,(Lp.coeFn_zero _ _ _).symm,
      (g.laplacian ν b).graph.zero_mem,contMDiff_const,HasCompactSupport.zero⟩
  · rintro f k ⟨u,v,H,hu,hv,h,hH,hc⟩ ⟨u',v',H',hu',hv',h',hH',hc'⟩
    refine ⟨u+u',v+v',H+H',?_,?_,(g.laplacian ν b).graph.add_mem h h',
      smooth_iff_inCoords.mpr (fun i => (smooth_inCoords hH i).add (smooth_inCoords hH' i)),
      hc.add hc'⟩
    · filter_upwards [hu,hu',Lp.coeFn_add u u'] with p hp hp' he
      rw [he,Pi.add_apply,Pi.add_apply,hp,hp']
    · filter_upwards [hv,hv',Lp.coeFn_add v v'] with p hp hp' he
      rw [he,Pi.add_apply,Pi.add_apply,hp,hp']
  · intro i φ
    exact ⟨_,_,_,(testVal_ae _ ν φ).symm,(testVal_ae _ ν (g.lapTest i φ)).symm,
      laplacian_test hν b i φ,smooth_extend _ contMDiffOn_chart _,compact_extend _ _⟩

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasureOnCompacts ν] in
theorem negLap_congr (g : Cometric d M) {F H : M → ℝ} {p : M} (he : F =ᶠ[𝓝 p] H)
    (i : M) (hp : p ∈ (coords d i).source) :
    g.negLap i F (coords d i p) = g.negLap i H (coords d i p) := by
  have ht := ((coords d i).symm.continuousAt ((coords d i).map_source hp)).tendsto
  rw [(coords d i).left_inv hp] at ht
  exact expression_congr (he.comp_tendsto ht)

/-- The local differential expression of the intrinsic positive Laplacian. -/
def positiveLap (g : Cometric d M) (F : M → ℝ) (p : M) :=
  g.negLap p F (coords d p p)

theorem positiveLap_chart (hν : g.IsVolume ν) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) :
    g.positiveLap F p = g.negLap i F (coords d i p) := by
  obtain ⟨χ,hχ⟩ := exists_unit_test (d := d) p
  obtain ⟨φ,hφ⟩ := localize_test p χ hF
  have he : F =ᶠ[𝓝 p] extend (coords d p) φ.f := by
    rw [hφ]
    filter_upwards [hχ] with q hq
    rw [Pi.mul_apply,hq,one_mul]
  let H := extend (coords d p) (g.lapTest p φ).f
  have hv (j : M) (hj : p ∈ (coords d j).source) : g.negLap j F (coords d j p) = H p := by
    rw [g.negLap_congr he j hj]
    have h := laplacian_pointwise hν (laplacian_test hν .dirichlet p φ)
      (smooth_extend _ contMDiffOn_chart φ) (smooth_extend _ contMDiffOn_chart (g.lapTest p φ)).continuous
      (testVal_ae _ ν φ).symm (testVal_ae _ ν (g.lapTest p φ)).symm
      j ((coords d j).map_source hj)
    rw [(coords d j).left_inv hj] at h
    exact h
  exact (hv p (mem_chart_source _ _)).trans (hv i hp).symm

theorem laplacian_compact_eq (hν : g.IsVolume ν) (b : Boundary)
    {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hc : HasCompactSupport F) :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (g.positiveLap F) ∧
    HasCompactSupport (g.positiveLap F) ∧
    ∃ u v : Lp ℝ 2 ν, F =ᵐ[ν] u ∧ g.positiveLap F =ᵐ[ν] v ∧
      (u,v) ∈ (g.laplacian ν b).graph := by
  obtain ⟨u,v,H,hu,hv,h,hH,hcH⟩ := laplacian_compact hν b hF hc
  have he : g.positiveLap F = H := by
    ext p
    have hp : p ∈ (coords d p).source := mem_chart_source _ _
    rw [positiveLap,laplacian_pointwise hν h hF hH.continuous hu hv p ((coords d p).map_source hp),
      (coords d p).left_inv hp]
  rw [he]
  exact ⟨hH,hcH,u,v,hu,hv,h⟩

theorem positiveLap_smooth (hν : g.IsVolume ν) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (g.positiveLap F) := by
  intro p
  obtain ⟨χ,hχ⟩ := exists_unit_test (d := d) p
  obtain ⟨φ,hφ⟩ := localize_test p χ hF
  have he : F =ᶠ[𝓝 p] extend (coords d p) φ.f := by
    rw [hφ]
    filter_upwards [hχ] with q hq
    rw [Pi.mul_apply,hq,one_mul]
  have hs := (laplacian_compact_eq hν .dirichlet
    (smooth_extend _ contMDiffOn_chart φ) (compact_extend _ φ)).1
  refine (hs p).congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  exact g.negLap_congr hq q (mem_chart_source _ _)

end Cometric

end Kirchhoff.Weights.Domains.Chart
