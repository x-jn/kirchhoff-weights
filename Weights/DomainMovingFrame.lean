module

public import Weights.DomainCometric
public import Weights.ChartFrame
public import Weights.ChartSelectCocycle

/-!
# A measurable isometric realization of covectors

The frames used on each piece of the countable partition are
orthonormal for the metric. Components in an overlapping chart may
jump across the pieces, but their pointwise norm is continuous.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)

def root (i : M) : Space d → Space d →L[ℝ] Space d :=
  (exists_frame (g.G i) (coords d i).open_target (g.smooth i) (g.symm i) (g.pos i)).choose

theorem root_continuous (i : M) : ContinuousOn (g.root i) (coords d i).target :=
  (exists_frame (g.G i) (coords d i).open_target (g.smooth i) (g.symm i) (g.pos i)).choose_spec.1

theorem root_pair (i : M) (y : Space d) (hy : y ∈ (coords d i).target) (u v : Space d) :
    ⟪g.root i y u,g.root i y v⟫ = ⟪g.G i y u,v⟫ :=
  (exists_frame (g.G i) (coords d i).open_target (g.smooth i)
    (g.symm i) (g.pos i)).choose_spec.2.1 y hy u v

variable [SecondCountableTopology M]

/-- Conversion of a covector in chart i at y to the global frame. -/
def frame (i : M) (y : Space d) : Space d →L[ℝ] Space d :=
  inFrame g.root i ((coords d i).symm y)

theorem frame_apply (i p : M) (hp : p ∈ (coords d i).source) :
    g.frame i (coords d i p) = inFrame g.root i p := by
  rw [frame, (coords d i).left_inv hp]

theorem frame_pair (i : M) (y : Space d) (hy : y ∈ (coords d i).target) (u v : Space d) :
    ⟪g.frame i y u,g.frame i y v⟫ = ⟪g.G i y u,v⟫ := by
  let p := (coords d i).symm y
  let j := selectChart d p
  have hp : p ∈ (coords d j).source := selectChart_mem d p
  have ht := g.transition i j p ((coords d i).map_target hy) hp u v
  rw [show coords d i p = y from (coords d i).right_inv hy] at ht
  exact (g.root_pair j _ ((coords d j).map_source hp) _ _).trans ht

theorem frame_surjective (i : M) (y : Space d) (hy : y ∈ (coords d i).target) :
    Function.Surjective (g.frame i y) := by
  apply (LinearMap.injective_iff_surjective (f := (g.frame i y).toLinearMap)).mp
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
  by_contra h
  have hh := g.pos i y hy u h
  rw [← g.frame_pair i y hy, show g.frame i y u = 0 from hu, inner_zero_left] at hh
  exact hh.false

theorem frame_norm (i : M) {u : Space d → Space d}
    (hu : ContinuousOn u (coords d i).target) :
    ContinuousOn (fun y => ‖g.frame i y (u y)‖) (coords d i).target :=
  continuousOn_norm_of_frame_pairing (g.smooth i).continuousOn (g.frame_pair i) hu

variable [IsManifold 𝓘(ℝ, Space d) ∞ M]

/-- The metric gradient in the selected orthonormal frames. -/
def grad (F : M → ℝ) (p : M) : Space d :=
  let i := selectChart d p
  g.root i (coords d i p) (_root_.gradient (inCoords d i F) (coords d i p))

theorem grad_at {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) :
    g.grad F p = g.frame i (coords d i p) (_root_.gradient (inCoords d i F) (coords d i p)) := by
  rw [g.frame_apply i p hp]
  exact (inFrame_gradient g.root hF i p hp).symm

theorem grad_symm {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i : M) (y : Space d) (hy : y ∈ (coords d i).target) :
    g.grad F ((coords d i).symm y) = g.frame i y (_root_.gradient (inCoords d i F) y) := by
  rw [g.grad_at hF i _ ((coords d i).map_target hy), (coords d i).right_inv hy]

theorem norm_grad_sq {F : M → ℝ} (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) :
    ‖g.grad F p‖ ^ 2 =
      ⟪g.G i (coords d i p) (_root_.gradient (inCoords d i F) (coords d i p)),
        _root_.gradient (inCoords d i F) (coords d i p)⟫ := by
  rw [← real_inner_self_eq_norm_sq, g.grad_at hF i p hp, g.frame_pair i _ ((coords d i).map_source hp)]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem frame_column (ν : Measure M) (i : M) (v : Space d) :
    AEStronglyMeasurable (fun y => g.frame i y v) (chartMeasure (coords d i) ν) := by
  have h : AEStronglyMeasurable (fun p => inFrame g.root i p v)
      ((chartMeasure (coords d i) ν).map (coords d i).symm) := by
    rw [map_symm_chartMeasure]
    exact aestronglyMeasurable_inFrame_apply g.root_continuous i (v := fun _ => v)
      aestronglyMeasurable_const
  exact h.comp_aemeasurable (chart_symm_aemeasurable _ _)

end Cometric

end Kirchhoff.Weights.Domains.Chart
