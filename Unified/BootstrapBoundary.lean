module

public import Unified.InverseDecay

@[expose] public section

/-!
# The boundary terms in the a priori estimate

At global ends the tested center is the same truncated node as in
the model. The external lines are those of the current orbit, so
only the external reference coordinates enter their residuals.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.MarkedFrames (Block)
open Cascade.Directions (asPair asPair_symm_bound)
open Cascade.Trial.Active (Periods)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {K : Type} {S : K → Type} {M W : ℕ} {I : ∀ k, S k}
    {μ α L η B a R κ : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ} {kind : Fin M → K}
    {A D : Periods S} {T : Bands (layout kind S₀ H₀ p) S}
    {X : (layout kind S₀ H₀ p).States S}

theorem boundary (h : Schedule a R U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hμ : α < μ) (htr : Truncation a R α μ η U S₀)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hsize : 2*L * η ≤ B)
    (hl : ∀ k j, Block (A k j)) (hr : ∀ k j, Block (D k j))
    (hc : BandsClose (layout kind S₀ H₀ p) A D T κ)
    (hf : FixedEnds (layout kind S₀ H₀ p) I T)
    (hx : ∀ i : Slot (layout kind S₀ H₀ p) I, ‖i.active X‖ ≤ L * i.scale μ) :
    let n := layout kind S₀ H₀ p
    EndComparisons n I A D α (fun e i => radius a R U S₀ H₀ p (node n e i)) T X X B := by
  apply boundary_comparisons hB hc hf hl hr
  · intro e _
    refine ⟨X e (first _ _) (I _),?_,?_⟩
    · rw [sub_self,map_zero]
      exact Submodule.zero_mem _
    · rw [sub_self,map_zero,norm_zero]
      exact mul_nonneg (h.radius_pos ..).le hB
  · intro e _
    refine ⟨X e (last _ _) (I _),?_,?_⟩
    · rw [sub_self,map_zero]
      exact Submodule.zero_mem _
    · rw [sub_self,map_zero,norm_zero]
      exact mul_nonneg (h.radius_pos ..).le hB
  · intro i
    apply i.fresh h hp hμ htr (by positivity : 0 ≤ 2*L) hsize _ le_rfl
    rw [mul_assoc]
    exact (asPair_symm_bound _).trans (mul_le_mul_of_nonneg_left (hx i) (by norm_num))

end Kirchhoff.Unified.Stage.Bootstrap
