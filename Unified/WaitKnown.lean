module

public import Unified.WaitKnownBase
public import Unified.WaitWindow

@[expose] public section

/-!
# The phase estimates for any fixed waiting family

The forecast uses the actual damping and the supplied three arrays.
The scale threshold may depend on the entire family. Above it, one
set of levels works for all stages and all permitted displacements.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Unified.Select
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Coupled
open Filter

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {Z N ρ μ ϑ : ℝ}
    {K p : ℕ} [NeZero p] {z : Param p} {V S H : ℝ → ℕ → ℝ}

theorem Selected.known_uniform (h : s.Selected μ K z)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : Transfer.Width s.a s.L⁻¹ (max s.A s.L) Z ρ ϑ (μ/4) K) :
    ∃ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
      (1/2000,1001/2000) s.a 1 (18/5) (factors z) b ∧
    ∀ θ σ : ℝ, 0 < θ → 0 < σ → ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (D B Y : ℝ) (q : Unified.Stage.Passive.Constants), 0 ≤ D → 0 ≤ B → 0 ≤ Y →
      ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Unified.Stage.WaitFamily s.a s.A ϑ g V S H →
        ∀ᶠ R : ℝ in atTop, Known s.X K z b θ μ δ ν (μ/4) D B R (V R) (S R) (H R)
          s.A s.L Z N Y q s.δ s.J g := by
  obtain ⟨b,hb,hh⟩ := h.known_of_boxes hμ hme hZ hN hNZ hK
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  obtain ⟨δ,ν,hδ,hν,hs,hR⟩ := hh θ σ hθ hσ
  refine ⟨δ,ν,hδ,hν,hs,?_⟩
  intro D B Y q hD hB hY g V S H w
  exact hR D B Y q hD hB hY g V S H w.toFamily (h.all_boxes_general w D)

theorem Selected.known_general (h : s.Selected μ K z)
    (w : Unified.Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hme : Measured s.m s.a 1 (18/5) s.δ N)
    (hZ : Real.exp 1 ≤ Z) (hN : s.a ≤ N) (hNZ : N^2 ≤ Z)
    (hK : Transfer.Width s.a s.L⁻¹ (max s.A s.L) Z ρ ϑ (μ/4) K) :
    ∃ b : Levels, Supports (itinerary s.P (factors z)) K (models s.X) (targetModels s.X)
      (1/2000,1001/2000) s.a 1 (18/5) (factors z) b ∧
    ∀ θ σ : ℝ, 0 < θ → 0 < σ → ∃ δ ν : ℝ, 0 < δ ∧ 0 < ν ∧ ν ≤ σ ∧
      ∀ (B Y : ℝ) (q : Unified.Stage.Passive.Constants), 0 ≤ B → 0 ≤ Y →
        ∀ᶠ R : ℝ in atTop, Known s.X K z b θ μ δ ν (μ/4) 1 B R (V R) (S R) (H R)
          s.A s.L Z N Y q s.δ s.J g := by
  obtain ⟨b,hb,hh⟩ := h.known_uniform hμ hme hZ hN hNZ hK
  refine ⟨b,hb,?_⟩
  intro θ σ hθ hσ
  obtain ⟨δ,ν,hδ,hν,hs,hR⟩ := hh θ σ hθ hσ
  exact ⟨δ,ν,hδ,hν,hs,fun B Y q hB hY => hR 1 B Y q zero_le_one hB hY g V S H w⟩

end Damping.Clusters.Certified
