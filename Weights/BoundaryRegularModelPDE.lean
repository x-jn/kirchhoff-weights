module

public import Weights.BoundaryRegularClassical
public import Weights.BoundaryRegularModel

@[expose] public section

/-!
# Euclidean realization of a smooth strong evolution

The initial time is included. The upper endpoint is excluded. For both
realizations, the damping term is the prescribed spectral multiplier
applied to the actual velocity.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Damping
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {T : ℝ} {P Q D : ℝ → H Ω}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {U : H Ω ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ g : Y → ℝ}

/-- Smooth physical fields for the given operator curves. -/
theorem euclidean_evolution (ho : IsOpen Ω)
    (h : Spectral.SmoothEvolution (laplacian Ω b) U ξ g T P Q)
    (hD : ∀ t ∈ Ico 0 T, Spectral.Multiplies U g (Q t) (D t)) :
    ∃ (Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W) := by
  obtain ⟨X,Z,rfl,hg,hs,hv,ha,he⟩ := h.physical_graph hD
  exact ⟨Z,kirchhoff_open_or_closure ho (convex_Ico 0 T) (uniqueDiffOn_Ico 0 T)
    hg hs hv ha he⟩

/-- A strong evolution determines its damping vector even when it is not
presented as a separate curve. -/
theorem euclidean_of_smoothEvolution (ho : IsOpen Ω)
    (h : Spectral.SmoothEvolution (laplacian Ω b) U ξ g T P Q) :
    ∃ (D Z : ℝ → H Ω) (F V A W : ℝ × Space d → ℝ),
      (∀ t ∈ Ico 0 T, Spectral.Multiplies U g (Q t) (D t)) ∧
      PointwiseKirchhoff Ω Ω (Ico 0 T) P Q Z D F V A W ∧
      (Bornology.IsBounded Ω → SmoothBoundary Ω →
        ClassicalKirchhoff Ω b (Ico 0 T) P Q Z D F V A W) := by
  obtain ⟨_,_,_,hE,_⟩ := h.equations
  obtain ⟨_,D,_,_,_,_,hD⟩ := hE.acceleration
  have hm (t : ℝ) (ht : t ∈ Ico 0 T) := (hD t ht).2.1
  obtain ⟨Z,F,V,A,W,hi,hb⟩ := euclidean_evolution ho h hm
  exact ⟨D,Z,F,V,A,W,hm,hi,hb⟩

end Kirchhoff.Weights.Domains
