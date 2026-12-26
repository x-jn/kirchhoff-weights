module

public import Weights.BoundaryRegularFamily
public import Weights.BoundaryRegularResult
public import Weights.TraceBoundaryResult
public import Weights.BoundaryChartDefining

/-!
# Smoothness and classical boundary values from real powers

These statements require no prior spatial regularity. It suffices to
assume control at arbitrarily high real exponents. High powers are taken
in the spectral calculus of the actual closed-gradient Laplacian.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {J : Set ℝ}

/-- All powers satisfy both their pointwise equations and their
Dirichlet or Neumann boundary condition, including at time endpoints. -/
theorem smooth_tower_with_boundary (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J) :
    ∃ F : ℕ → ℝ × Space d → ℝ, (∀ k, ContDiffOn ℝ ∞ (F k) (J ×ˢ closure Ω)) ∧
      ∀ k t, t ∈ J → (fun x => F k (t,x)) =ᵐ[μ Ω] u k t ∧
        ClassicalBoundary Ω b (fun x => F k (t,x)) ∧
        EqOn (negLapWithin (closure Ω) (fun x => F k (t,x)))
          (fun x => F (k+1) (t,x)) (closure Ω) := by
  obtain ⟨F,hF,he,_⟩ := smooth_closure ho hb hs hJ hJ' u hgraph hsmooth
  refine ⟨F,hF,fun k t ht => ⟨he k t ht,?_,?_⟩⟩
  · exact boundary_value ho hb hs (hgraph k t ht) (he k t ht) (smooth_slice (hF k) ht)
  · exact negLapWithin_of_graph ho hs (hgraph k t ht) (he k t ht) (he (k+1) t ht)
      (smooth_slice (hF k) ht) (smooth_slice (hF (k+1)) ht).continuousOn

/-- A single vector in domains of arbitrarily high real powers. -/
theorem smooth_spectral_vector (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) {x : H Ω}
    (h : ∀ k : ℕ, ∃ q : ℝ, (k : ℝ) ≤ q ∧ ∃ y,
      HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b) q x y) :
    ∃ f : Space d → ℝ, ContDiffOn ℝ ∞ f (closure Ω) ∧
      f =ᵐ[μ Ω] x ∧ ClassicalBoundary Ω b f := by
  obtain ⟨u,hu,hg⟩ := spectralPower_graph_tower h
  obtain ⟨F,hF,he,_⟩ := smooth_spatial_closure ho hb hs u hg
  refine ⟨F 0,hF 0,?_,boundary_value ho hb hs (hg 0) (he 0) (hF 0)⟩
  rw [← hu]
  exact he 0

/-- A strong smooth curve with smooth images under cofinally many real
powers has a jointly smooth representative with classical boundary values. -/
theorem smooth_spectral_closure (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    {x : ℝ → H Ω} (hx : ContDiffOn ℝ ∞ x J)
    (h : ∀ k : ℕ, ∃ q : ℝ, (k : ℝ) ≤ q ∧ ∃ y : ℝ → H Ω, ContDiffOn ℝ ∞ y J ∧
      ∀ t ∈ J, HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
        q (x t) (y t)) :
    ∃ F : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ F (J ×ˢ closure Ω) ∧
      ∀ t ∈ J, (fun z => F (t,z)) =ᵐ[μ Ω] x t ∧ ClassicalBoundary Ω b (fun z => F (t,z)) := by
  obtain ⟨u,hu,hg,hsu⟩ := smooth_spectralPower_graph_tower hx h
  obtain ⟨F,hF,he⟩ := smooth_tower_with_boundary ho hb hs hJ hJ' u hg hsu
  refine ⟨F 0,hF 0,fun t ht => ⟨?_,(he 0 t ht).2.1⟩⟩
  rw [← hu ht]
  exact (he 0 t ht).1

end Kirchhoff.Weights.Domains
