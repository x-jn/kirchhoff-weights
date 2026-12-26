module

public import Weights.BoundaryRegularEnergy
import Mathlib.Tactic.Module

/-!
# The velocity, acceleration and damping image in the operator domain

Only the first three levels of the graph tower are used here. Differentiating
the first graph pair twice handles the velocity and acceleration. The strong
equation supplies graph membership for the damping image by linearity.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set
open scoped ContDiff RealInnerProductSpace

private theorem recover_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Submodule ℝ (E × E)) {a b w g f : E} (ha : (a,b) ∈ D) (hg : (g,f) ∈ D)
    {c : ℝ} (he : a + (2 : ℝ) • w + c • g = 0) :
    ∃ z, (w,z) ∈ D := by
  have he' : w = (-((1 : ℝ)/2)) • (a + c • g) := by
    calc
      w = (1 / 2 : ℝ) • (a + (2 : ℝ) • w + c • g) +
            (-((1 : ℝ)/2)) • (a + c • g) := by module
      _ = _ := by rw [he,smul_zero,zero_add]
  rw [he']
  exact ⟨(-((1 : ℝ)/2)) • (b + c • f),D.smul_mem (-((1 : ℝ)/2))
    (D.add_mem ha (D.smul_mem c hg))⟩

variable {d : ℕ} {Ω : Set (Space d)} {J : Set ℝ} {b : Boundary}
  {U : ℕ → ℝ → H Ω} {v a w : ℝ → H Ω}

theorem evolution_graph (ho : IsOpen Ω) (hJ : UniqueDiffOn ℝ J)
    (hgraph : ∀ k, ∀ t ∈ J, (U k t,U (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (U k) J)
    (hv : ∀ t ∈ J, HasDerivWithinAt (U 0) (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2 : ℝ) • w t + (1 + ⟪U 1 t,U 0 t⟫) • U 1 t = 0)
    {t : ℝ} (ht : t ∈ J) :
    (∃ y, (v t,y) ∈ (laplacian Ω b).graph) ∧
    (∃ y, (a t,y) ∈ (laplacian Ω b).graph) ∧
    (∃ y, (w t,y) ∈ (laplacian Ω b).graph) := by
  have hv' : EqOn v (derivWithin (U 0) J) J :=
    fun s hs => ((hv s hs).derivWithin (hJ s hs)).symm
  have hg (s : ℝ) (hs : s ∈ J) :
      (v s,derivWithin (U 1) J s) ∈ (laplacian Ω b).graph := by
    rw [hv' hs]
    exact BoundaryJet.graph_deriv ho hJ (hgraph 0) (hsmooth 0) (hsmooth 1) hs
  have hs : ContDiffOn ℝ ∞ v J := ((hsmooth 0).derivWithin hJ (by simp)).congr hv'
  have h := BoundaryJet.graph_deriv ho hJ hg hs ((hsmooth 1).derivWithin hJ (by simp)) ht
  rw [(ha t ht).derivWithin (hJ t ht)] at h
  exact ⟨⟨_,hg t ht⟩,⟨_,h⟩,recover_graph _ h (hgraph 1 t ht) (heq t ht)⟩

end Kirchhoff.Weights.Domains
