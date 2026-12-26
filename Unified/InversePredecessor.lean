module

public import Unified.InverseTransition
public import Unified.BootstrapPrefix

@[expose] public section

/-!
# Inheriting the line equations from the old solution

The prefix has no edges in the initial case. The appended model
is exactly the moving reference at every node of the last edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Cascade.UniformInverse Module
open Cascade.Directions (axis asPair)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (along)
open Bootstrap (prior old)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {ι : Type} {S : ι → Type} {M : ℕ}
    {kind : Fin (M+1) → ι} {I : ∀ k, S k} {P Q : Periods S}
    {S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ} {r w : ℕ → ℝ} {κ : ℝ}
    {T : Bands (layout kind S₀ H₀ p) S}
    {A : Bands (prior kind S₀ H₀ p) S}
    {Y Z : (layout kind S₀ H₀ p).States S}

theorem prefix_aligned (h : OnLines (prior kind S₀ H₀ p) I P Q A (old Z) (old Y))
    (hn : Y (Fin.last M) = Z (Fin.last M)) :
    Aligned (layout kind S₀ H₀ p) I P Q Z Y := by
  have he (e : Fin (M+1)) (he : M ≤ e.val) : (Y-Z) e = 0 := by
    have eq : e = Fin.last M := Fin.ext (by simp; omega)
    rw [Pi.sub_apply,eq,hn,sub_self]
  constructor
  · intro e h₀
    by_cases hlt : e.val < M
    · exact h.initial ⟨e.val,hlt⟩ h₀
    rw [he e (le_of_not_gt hlt)]
    simp
  · intro e h₁
    rw [he e h₁.ge]
    simp

namespace Passive.Slot

variable (i : Slot (layout kind S₀ H₀ p) I)

def predecessor (hi : i.markIndex < M) : Slot (prior kind S₀ H₀ p) I where
  edge := ⟨i.edge.val,by unfold markIndex at hi; split at hi <;> omega⟩
  pair := i.pair
  external := i.external
  future := i.future

end Passive.Slot

theorem prefix_retained {B : (prior kind S₀ H₀ p).States S}
    (h : OnLines (prior kind S₀ H₀ p) I P Q A B (old Y))
    (ha : BandsClose (prior kind S₀ H₀ p) P Q A κ)
    (hc : ∀ i : Slot (layout kind S₀ H₀ p) I, ∀ hi : i.markIndex < M,
      r i.inner * ‖axis ((i.predecessor hi).product A) (i.vector P Q) -
        axis (i.product T) (i.vector P Q)‖ ≤ w i.inner) :
    RetainedLines (layout kind S₀ H₀ p) I P Q T Y r w := by
  intro i hi
  exact ⟨_,(i.predecessor hi).det ha,(i.predecessor hi).line_mem h,hc i hi⟩

end Kirchhoff.Unified.Stage
