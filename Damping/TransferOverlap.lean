module

public import Damping.ArcsEvent

@[expose] public section

/-!
# Recentring a selected hit

A smaller fixed window suffices for continuity of the trial map, while
the comparison estimates use the moving window. Both constructions
stop the same physical arc at the same point.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Set

variable {T τ τ₀ δ σ m ρ t u : ℝ} {x v : ℝ → ℝ}

theorem half_inside (h : |τ-τ₀| ≤ δ/4) :
    Icc (τ₀-δ/2) (τ₀+δ/2) ⊆ Icc (τ-δ) (τ+δ) := by
  have hp := abs_nonneg (τ-τ₀)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem narrow (h : Hit T τ δ σ m ρ x v t) (hu : |τ-τ₀| ≤ δ/4)
    (ht : |t-τ| < δ/4) : Hit T τ₀ (δ/2) σ m ρ x v t := by
  have hi := half_inside hu
  have hp := h.width
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ht
  exact ⟨⟨h.sign,h.margin,by positivity,by linarith [h.left],by linarith [h.right]⟩,
    ⟨by linarith,by linarith⟩,h.zero,
    fun _ hs => h.sign_speed _ (hi hs),fun _ hs => h.unique _ (hi hs)⟩

theorem same_hit (h : Hit T τ δ σ m ρ x v t) (h₀ : Hit T τ₀ (δ/2) σ m ρ x v u)
    (hu : |τ-τ₀| ≤ δ/4) : Hit T τ δ σ m ρ x v u := by
  rw [h.unique u (half_inside hu (Ioo_subset_Icc_self h₀.arrival)) h₀.zero]
  exact h

end Damping.Transfer.Modal

