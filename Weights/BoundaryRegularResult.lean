module

public import Weights.BoundaryRegularExtension
public import Weights.BoundaryRegularClosure

/-!
# Smoothness to the boundary for both Euclidean Laplacians

Successive operator images need only be smooth in the strong L² topology.
The conclusion is joint smoothness, including the endpoints of the time
interval and the boundary of the domain.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter MeasureTheory
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {J : Set ℝ}

/-- Joint boundary regularity from the actual graphs of the iterated
Dirichlet or variational Neumann Laplacian. -/
theorem smooth_closure (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J) :
    ∃ F : ℕ → ℝ × Space d → ℝ,
      (∀ k, ContDiffOn ℝ ∞ (F k) (J ×ˢ closure Ω)) ∧
      (∀ k t, t ∈ J → (fun x => F k (t,x)) =ᵐ[μ Ω] u k t) ∧
      ∀ k t, t ∈ J → ∀ x ∈ Ω,
        negLap (fun y => F k (t,y)) x = F (k+1) (t,x) := by
  obtain ⟨F,hF,he,ht⟩ := smooth_interior ho u hgraph hsmooth
  obtain ⟨G,hG,hGF⟩ := extend_smooth_tower ho hb hs hJ hJ' hgraph hsmooth hF he ht
  have hrep (k : ℕ) (t : ℝ) (h : t ∈ J) :
      (fun x => G k (t,x)) =ᵐ[μ Ω] u k t := by
    refine EventuallyEq.trans ?_ (he k t h)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hGF k (show (t,x) ∈ J ×ˢ Ω from ⟨h,hx⟩)
  refine ⟨G,hG,hrep,fun k t h x hx => ?_⟩
  exact pointwise_laplacian ho (hgraph k t h) (hrep k t h) (hrep (k+1) t h)
    ((smooth_slice (hG k) h).mono subset_closure)
    ((smooth_slice (hG (k+1)) h).continuousOn.mono subset_closure) hx

/-- A continuous representative in the open domain has precisely these
values on its smooth extension. -/
theorem extend_continuous_representative (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    {u : ℕ → ℝ → H Ω}
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J)
    {f : ℝ × Space d → ℝ} (hf : ∀ t ∈ J, ContinuousOn (fun x => f (t,x)) Ω)
    (he : ∀ t ∈ J, (fun x => f (t,x)) =ᵐ[μ Ω] u 0 t) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧
      EqOn G f (J ×ˢ Ω) := by
  obtain ⟨G,hG,hrep,_⟩ := smooth_closure ho hb hs hJ hJ' u hgraph hsmooth
  refine ⟨G 0,hG 0,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  exact Measure.eqOn_open_of_ae_eq ((hrep 0 t ht).trans (he t ht).symm) ho
    ((smooth_slice (hG 0) ht).continuousOn.mono subset_closure) (hf t ht) hx

/-- Stationary version with the equation evaluated on the entire closure
using derivatives relative to the closed domain. -/
theorem smooth_spatial_closure (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (u : ℕ → H Ω)
    (hgraph : ∀ k, (u k,u (k+1)) ∈ (laplacian Ω b).graph) :
    ∃ F : ℕ → Space d → ℝ,
      (∀ k, ContDiffOn ℝ ∞ (F k) (closure Ω)) ∧
      (∀ k, F k =ᵐ[μ Ω] u k) ∧
      ∀ k, EqOn (negLapWithin (closure Ω) (F k)) (F (k+1)) (closure Ω) := by
  obtain ⟨G,hG,hrep,_⟩ := smooth_closure ho hb hs (J := univ) convex_univ
    uniqueDiffOn_univ (fun k _ => u k) (fun k _ _ => hgraph k)
    (fun _ => contDiffOn_const)
  have h (k : ℕ) := smooth_slice (hG k) (mem_univ (0 : ℝ))
  have he (k : ℕ) := hrep k 0 (mem_univ _)
  exact ⟨fun k x => G k (0,x),h,he,fun k => negLapWithin_of_graph ho hs (hgraph k)
    (he k) (he (k+1)) (h k) (h (k+1)).continuousOn⟩

end Kirchhoff.Weights.Domains
