module

public import Weights.ChartSelect
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

/-!
# Coordinate gradients in a common selected frame

The local gradient represents a differential by the Euclidean inner
product. Thus the transpose of the chart transition derivative is the
correct transformation. We compare the two scalar coordinate functions
only on an open neighbourhood of the point in the overlap.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem change_gradient {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i j p : M) (hi : p ∈ (chartAt (Space d) i).source)
    (hj : p ∈ (chartAt (Space d) j).source) :
    (fderiv ℝ («change» j i) (chartAt (Space d) j p)).adjoint
      (_root_.gradient (F ∘ (chartAt (Space d) i).symm) (chartAt (Space d) i p)) =
      _root_.gradient (F ∘ (chartAt (Space d) j).symm) (chartAt (Space d) j p) := by
  let e := chartAt (Space d) i
  let f := chartAt (Space d) j
  let C := «change» (d := d) j i
  have hx : C (f p) = e p := by
    change e (f.symm (f p)) = e p
    rw [f.left_inv hj]
  have hU : f.target ∩ f.symm ⁻¹' e.source ∈ 𝓝 (f p) :=
    (f.symm.isOpen_inter_preimage e.open_source).mem_nhds
      ⟨f.map_source hj,mem_preimage.mpr (by rw [f.left_inv hj]; exact hi)⟩
  have hs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target :=
    (hF.comp_contMDiffOn (contMDiffOn_chart_symm (x := i))).contDiffOn
  have hct : C (f p) ∈ e.target := hx.symm ▸ e.map_source hi
  have h₁ := ((hs.contDiffAt (e.open_target.mem_nhds hct)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := (((smooth_change (d := d) j i).contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have he : F ∘ f.symm =ᶠ[𝓝 (f p)] (F ∘ e.symm) ∘ C := by
    filter_upwards [hU] with y hy
    change F (f.symm y) = F (e.symm (e (f.symm y)))
    rw [e.left_inv hy.2]
  have hd : fderiv ℝ (F ∘ f.symm) (f p) =
      (fderiv ℝ (F ∘ e.symm) (C (f p))).comp (fderiv ℝ C (f p)) :=
    ((h₁.comp (f p) h₂).congr_of_eventuallyEq he).fderiv
  rw [hx] at hd
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left]
  exact (DFunLike.congr_fun hd v).symm

/-- The selected representation of the differential is independent
of the chart in which the gradient is first computed. -/
theorem inFrame_gradient [SecondCountableTopology M]
    (B : M → Space d → Space d →L[ℝ] Space d) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (chartAt (Space d) i).source) :
    inFrame B i p (_root_.gradient (F ∘ (chartAt (Space d) i).symm) (chartAt (Space d) i p)) =
      B (selectChart d p) (chartAt (Space d) (selectChart d p) p)
        (_root_.gradient (F ∘ (chartAt (Space d) (selectChart d p)).symm)
          (chartAt (Space d) (selectChart d p) p)) := by
  exact congrArg (B (selectChart d p) (chartAt (Space d) (selectChart d p) p))
    (change_gradient hF i (selectChart d p) p hp (selectChart_mem d p))

/-- The actual selected components of a smooth differential form a
Borel vector field, without any joint measurability in the chart label. -/
theorem measurable_selected_gradient [SecondCountableTopology M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {B : M → Space d → Space d →L[ℝ] Space d}
    (hB : ∀ i, ContinuousOn (B i) (chartAt (Space d) i).target) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) :
    Measurable (fun p =>
      B (selectChart d p) (chartAt (Space d) (selectChart d p) p)
        (_root_.gradient (F ∘ (chartAt (Space d) (selectChart d p)).symm)
          (chartAt (Space d) (selectChart d p) p))) := by
  classical
  let G (i p : M) := B i (chartAt (Space d) i p)
    (_root_.gradient (F ∘ (chartAt (Space d) i).symm) (chartAt (Space d) i p))
  have hm (i : M) : Measurable ((chartAt (Space d) i).source.indicator (G i)) := by
    let e := chartAt (Space d) i
    have hs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target :=
      (hF.comp_contMDiffOn (contMDiffOn_chart_symm (x := i))).contDiffOn
    have hg : ContinuousOn (_root_.gradient (F ∘ e.symm)) e.target :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp_continuousOn
        (hs.fderiv_of_isOpen (m := ∞) e.open_target (by simp)).continuousOn
    have hc : ContinuousOn (G i) e.source :=
      ((hB i).clm_apply hg).comp e.continuousOn (fun _ hx => e.map_source hx)
    rw [← piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const e.open_source.measurableSet
  have he : (fun p => G (selectChart d p) p) =
      fun p => (chartAt (Space d) (selectChart d p)).source.indicator (G (selectChart d p)) p :=
    funext fun p => (indicator_of_mem (selectChart_mem d p) _).symm
  change Measurable (fun p => G (selectChart d p) p)
  rw [he]
  exact measurable_selectChart_apply d hm

omit [IsManifold 𝓘(ℝ, Space d) ∞ M] in
/-- A statement holding almost everywhere in each chart holds almost
everywhere for the selected chart. The predicate itself may depend on
the chart index. Countability prevents any uncountable union of null sets. -/
theorem ae_selectChart [SecondCountableTopology M] [MeasurableSpace M]
    {ν : Measure M} {P : M → M → Prop}
    (h : ∀ i, ∀ᵐ p ∂ν, p ∈ (chartAt (Space d) i).source → P i p) :
    ∀ᵐ p ∂ν, P (selectChart d p) p := by
  have := (countable_range_selectChart (M := M) d).to_subtype
  filter_upwards [ae_all_iff.mpr fun j : range (selectChart (M := M) d) => h j] with p hp
  exact hp ⟨selectChart d p,p,rfl⟩ (selectChart_mem d p)

end Kirchhoff.Weights.Domains.Chart
