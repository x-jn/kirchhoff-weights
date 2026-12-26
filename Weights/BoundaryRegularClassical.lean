module

public import Weights.BoundaryRegularResult
public import Weights.BoundaryRegularEquation
public import Weights.BoundaryRegularEvolutionGraph
public import Weights.TraceBoundaryResult

/-!
# The classical boundary problem for a smooth strong graph solution

The same representatives solve the interior equation and, on a bounded
smooth domain, its relative version on the closure. The boundary condition
applies also to the velocity, acceleration and damping image.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω S : Set (Space d)} {b : Boundary} {J : Set ℝ}
  {U : ℕ → ℝ → H Ω} {u v a w : ℝ → H Ω} {F V A W : ℝ × Space d → ℝ}

theorem PointwiseKirchhoff.restrict (h : PointwiseKirchhoff Ω S J u v a w F V A W)
    (ho : IsOpen Ω) (hsub : Ω ⊆ S) :
    PointwiseKirchhoff Ω Ω J u v a w F V A W := by
  have hm : J ×ˢ Ω ⊆ J ×ˢ S := prod_mono Subset.rfl hsub
  refine ⟨h.1.mono hm,h.2.1.mono hm,h.2.2.1.mono hm,h.2.2.2.1.mono hm,fun t ht => ?_⟩
  obtain ⟨hu,hv,ha,hw,hi,he⟩ := h.2.2.2.2 t ht
  refine ⟨hu,hv,ha,hw,hi,fun x hx => ⟨(he x (hsub hx)).1,(he x (hsub hx)).2.1,?_⟩⟩
  rw [negLapWithin_eq ho Subset.rfl hx]
  exact h.interior ho hsub ht hx

/-- Smooth fields and their classical traces on a bounded smooth domain. -/
def ClassicalKirchhoff (Ω : Set (Space d)) (b : Boundary) (J : Set ℝ)
    (u v a w : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ) : Prop :=
  PointwiseKirchhoff Ω (closure Ω) J u v a w F V A W ∧
  ∀ t ∈ J, ClassicalBoundary Ω b (fun x => F (t,x)) ∧
    ClassicalBoundary Ω b (fun x => V (t,x)) ∧
    ClassicalBoundary Ω b (fun x => A (t,x)) ∧
    ClassicalBoundary Ω b (fun x => W (t,x))

theorem kirchhoff_closure (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hgraph : ∀ k, ∀ t ∈ J, (U k t,U (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (U k) J)
    (hv : ∀ t ∈ J, HasDerivWithinAt (U 0) (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪U 1 t,U 0 t⟫) • U 1 t = 0) :
    ∃ F V A W, ClassicalKirchhoff Ω b J (U 0) v a w F V A W := by
  obtain ⟨F,hF,he,_⟩ := smooth_closure ho hb hs hJ hJ' U hgraph hsmooth
  obtain ⟨V,A,W,h⟩ := pointwise_of_graph ho subset_closure Subset.rfl hJ'
    (hs.uniqueDiffOnClosure ho) (hsmooth 0) (hsmooth 1) (hF 0) (hF 1) (he 0) (he 1)
    (hgraph 0) hv ha heq
  refine ⟨F 0,V,A,W,h,fun t ht => ?_⟩
  obtain ⟨⟨_,hgv⟩,⟨_,hga⟩,⟨_,hgw⟩⟩ := evolution_graph ho hJ' hgraph hsmooth hv ha heq ht
  obtain ⟨hu',hv',ha',hw',_⟩ := h.2.2.2.2 t ht
  exact ⟨boundary_value ho hb hs (hgraph 0 t ht) hu' (smooth_slice h.1 ht),
    boundary_value ho hb hs hgv hv' (smooth_slice h.2.1 ht),
    boundary_value ho hb hs hga ha' (smooth_slice h.2.2.1 ht),
    boundary_value ho hb hs hgw hw' (smooth_slice h.2.2.2.1 ht)⟩

/-- No regularity of an arbitrary open set is assumed. When it is
bounded with smooth boundary the very same fields extend smoothly. -/
theorem kirchhoff_open_or_closure (ho : IsOpen Ω) (hJ : Convex ℝ J)
    (hJ' : UniqueDiffOn ℝ J)
    (hgraph : ∀ k, ∀ t ∈ J, (U k t,U (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (U k) J)
    (hv : ∀ t ∈ J, HasDerivWithinAt (U 0) (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪U 1 t,U 0 t⟫) • U 1 t = 0) :
    ∃ F V A W, PointwiseKirchhoff Ω Ω J (U 0) v a w F V A W ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω b J (U 0) v a w F V A W) := by
  by_cases h : Bornology.IsBounded Ω ∧ SmoothBoundary Ω
  · obtain ⟨f,r,z,d,hf⟩ := kirchhoff_closure ho h.1 h.2 hJ hJ' hgraph hsmooth hv ha heq
    exact ⟨f,r,z,d,hf.1.restrict ho subset_closure,fun _ _ => hf⟩
  · obtain ⟨f,r,z,d,hf⟩ := kirchhoff_interior ho hJ' hgraph hsmooth hv ha heq
    exact ⟨f,r,z,d,hf,fun hb hs => (h ⟨hb,hs⟩).elim⟩

end Kirchhoff.Weights.Domains
