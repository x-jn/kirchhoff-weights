module

public import Weights.DomainMovingFrame
public import Weights.DomainManifoldTest

/-!
# Smooth functions with compact support have L² gradients

The gradient field is measurable in the chosen frames. Its pointwise
norm is continuous and supported on the support of the function.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  {F : M → ℝ}

theorem continuous_norm_grad (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) :
    Continuous (fun p => ‖g.grad F p‖) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := coords d p
  have hs := smooth_inCoords hF p
  have hg : ContinuousOn (_root_.gradient (inCoords d p F)) e.target :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp_continuousOn
      (hs.fderiv_of_isOpen (m := ∞) e.open_target (by simp)).continuousOn
  have hc : ContinuousOn (fun q => ‖g.grad F q‖) e.source := by
    refine ((g.frame_norm p hg).comp e.continuousOn (fun _ hx => e.map_source hx)).congr ?_
    intro q hq
    exact congrArg norm (g.grad_at hF p q hq)
  exact hc.continuousAt (e.open_source.mem_nhds (mem_chart_source _ _))

omit [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem grad_zero {p : M} (h : p ∉ tsupport F) : g.grad F p = 0 := by
  let i := selectChart d p
  let e := coords d i
  have hp : p ∈ e.source := selectChart_mem d p
  have he : inCoords d i F =ᶠ[𝓝 (e p)] (fun _ => (0 : ℝ)) := by
    have hc := e.symm.continuousAt (e.map_source hp)
    have hs : e.symm (e p) ∉ tsupport F := by rwa [e.left_inv hp]
    filter_upwards [hc.eventually ((isClosed_tsupport F).isOpen_compl.mem_nhds hs)] with y hy
    exact (show F (e.symm y) = 0 from image_eq_zero_of_notMem_tsupport hy)
  have hd : _root_.gradient (inCoords d i F) (e p) = 0 := by
    unfold gradient
    rw [he.fderiv_eq]
    simp
  exact (congrArg (g.root i (e p)) hd).trans (map_zero _)

omit [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem grad_support (F : M → ℝ) : tsupport (g.grad F) ⊆ tsupport F :=
  closure_minimal (support_subset_iff'.mpr (fun _ => g.grad_zero)) (isClosed_tsupport _)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem measurable_grad (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) :
    Measurable (g.grad F) :=
  measurable_selected_gradient g.root_continuous hF

theorem memLp_grad (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (hs : HasCompactSupport F) :
    MemLp (g.grad F) 2 ν := by
  have hs' : HasCompactSupport (g.grad F) :=
    hs.of_isClosed_subset (isClosed_tsupport _) (g.grad_support F)
  refine ((g.continuous_norm_grad hF).memLp_of_hasCompactSupport hs'.norm).mono
    (g.measurable_grad hF).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => (norm_norm _).ge

end Cometric

end Kirchhoff.Weights.Domains.Chart
