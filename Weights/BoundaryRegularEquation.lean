module

public import Weights.BoundaryRegularClosure
public import Weights.BoundaryRegularDynamics

/-!
# From the strong equation to the classical Kirchhoff equation

The four fields represent displacement, velocity, acceleration and
the damping operator applied to the velocity. The same proof works on
Ω and on its closure, using relative derivatives at boundary points.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω S : Set (Space d)} {J : Set ℝ} {b : Boundary}
  {u g v a w : ℝ → H Ω} {F G V A W : ℝ × Space d → ℝ}

/-- The physical spacetime equation with actual Lebesgue integrals.
Here S is the open domain or its closure. -/
def PointwiseKirchhoff (Ω S : Set (Space d)) (J : Set ℝ)
    (u v a w : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F (J ×ˢ S) ∧ ContDiffOn ℝ ∞ V (J ×ˢ S) ∧
  ContDiffOn ℝ ∞ A (J ×ˢ S) ∧ ContDiffOn ℝ ∞ W (J ×ˢ S) ∧
  ∀ t ∈ J, (fun x => F (t,x)) =ᵐ[μ Ω] u t ∧ (fun x => V (t,x)) =ᵐ[μ Ω] v t ∧
    (fun x => A (t,x)) =ᵐ[μ Ω] a t ∧ (fun x => W (t,x)) =ᵐ[μ Ω] w t ∧
    Integrable (gradSquare (fun x => F (t,x))) (μ Ω) ∧
    ∀ x ∈ S, HasDerivWithinAt (fun s => F (s,x)) (V (t,x)) J t ∧
      HasDerivWithinAt (fun s => V (s,x)) (A (t,x)) J t ∧
      A (t,x) + 2 * W (t,x) + (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) *
        negLapWithin S (fun z => F (t,z)) x = 0

/-- On the open domain the relative equation is the ordinary coordinate
equation, without any boundary derivative convention. -/
theorem PointwiseKirchhoff.interior (h : PointwiseKirchhoff Ω S J u v a w F V A W)
    (ho : IsOpen Ω) (hsub : Ω ⊆ S) {t : ℝ} (ht : t ∈ J) {x : Space d} (hx : x ∈ Ω) :
    A (t,x) + 2 * W (t,x) + (1 + ∫ y in Ω, gradSquare (fun z => F (t,z)) y) *
      negLap (fun z => F (t,z)) x = 0 := by
  have he := ((h.2.2.2.2 t ht).2.2.2.2.2 x (hsub hx)).2.2
  rwa [negLapWithin_eq ho hsub hx] at he

theorem pointwise_of_graph (ho : IsOpen Ω) (hsub : Ω ⊆ S) (hdense : S ⊆ closure Ω)
    (hJ : UniqueDiffOn ℝ J) (hS : UniqueDiffOn ℝ S)
    (hu : ContDiffOn ℝ ∞ u J) (hg : ContDiffOn ℝ ∞ g J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ S)) (hG : ContDiffOn ℝ ∞ G (J ×ˢ S))
    (he : ∀ t ∈ J, (fun x => F (t,x)) =ᵐ[μ Ω] u t)
    (he' : ∀ t ∈ J, (fun x => G (t,x)) =ᵐ[μ Ω] g t)
    (hgraph : ∀ t ∈ J, (u t,g t) ∈ (laplacian Ω b).graph)
    (hv : ∀ t ∈ J, HasDerivWithinAt u (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪g t,u t⟫) • g t = 0) :
    ∃ V A W, PointwiseKirchhoff Ω S J u v a w F V A W := by
  obtain ⟨V,A,W,hV,hA,hW,h⟩ :=
    spacetime_representatives ho hsub hJ hS hu hg hf hG he he' hv ha heq
  refine ⟨V,A,W,hf,hV,hA,hW,?_⟩
  intro t ht
  obtain ⟨hev,hea,hew,h'⟩ := h t ht
  have hft := smooth_slice hf ht
  have hgt := smooth_slice hG ht
  obtain ⟨hi,hi'⟩ := gradient_integral ho (hgraph t ht) (he t ht) (hft.mono hsub)
  have hneg : EqOn (negLap (fun x => F (t,x))) (fun x => G (t,x)) Ω :=
    fun _ hx => pointwise_laplacian ho (hgraph t ht) (he t ht) (he' t ht)
      (hft.mono hsub) (hgt.continuousOn.mono hsub) hx
  have hneg' := ((negLapWithin_eq ho hsub).trans hneg).of_subset_closure
    (negLapWithin_smooth hS hft).continuousOn hgt.continuousOn hsub hdense
  refine ⟨he t ht,hev,hea,hew,hi,fun x hx => ?_⟩
  rw [hi',hneg' hx]
  exact h' x hx

theorem kirchhoff_interior (ho : IsOpen Ω) (hJ : UniqueDiffOn ℝ J)
    {U : ℕ → ℝ → H Ω}
    (hgraph : ∀ k, ∀ t ∈ J, (U k t,U (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (U k) J)
    (hv : ∀ t ∈ J, HasDerivWithinAt (U 0) (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪U 1 t,U 0 t⟫) • U 1 t = 0) :
    ∃ F V A W, PointwiseKirchhoff Ω Ω J (U 0) v a w F V A W := by
  obtain ⟨F,hF,he,_⟩ := smooth_interior ho U hgraph hsmooth
  exact ⟨F 0,pointwise_of_graph ho Subset.rfl subset_closure hJ ho.uniqueDiffOn
    (hsmooth 0) (hsmooth 1) (hF 0) (hF 1) (he 0) (he 1) (hgraph 0) hv ha heq⟩

end Kirchhoff.Weights.Domains
