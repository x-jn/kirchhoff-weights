module

public import Weights.FactorsMargins
public import Weights.FactorsSpecial

@[expose] public section

/-!
# Hyperbolic periods used for preparation

The prior long stay is hyperbolic for both new letters. For the first
F introduction the relevant part of the band is empty. The statement
below invokes a multiplier estimate only on halves actually in the band.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates

variable {p K : ℕ} [NeZero p] {a f g lo hi β E : ℝ}
  {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T} {z : Param p}

theorem CutBox.distinguished (B : CutBox P V lo hi)
    (H : Chosen (piecesOf P) a f g lo hi K z) :
    let r := itinerary P (factors z)
    (∀ i, r.H i (removeEdge i + 1)) ∧
    (∀ i : Label, 0 < i.1 → r.H i (introEdge i)) ∧
    (∀ i : Label, 0 < i.1 → r.H i (4*i.1-4)) := by
  intro r
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,d⟩
    cases d
    · exact (B.special H j).2.1
    · exact (B.special H j).2.2.2.1
  · rintro ⟨j|j,d⟩ hj
    · exact (lt_irrefl 0 hj).elim
    cases d
    · rw [show introEdge (j+1,.F) = 4*j by simp [introEdge]; omega]
      exact (B.special H j).1
    · rw [show introEdge (j+1,.G) = 4*j+2 by simp [introEdge]; omega]
      exact (B.special H j).2.2.1
  · rintro ⟨j|j,d⟩ hj
    · exact (lt_irrefl 0 hj).elim
    rw [show 4*(j+1,d).1-4 = 4*j by dsimp; omega]
    cases d
    · exact (B.special H j).1
    · exact (B.special H j).2.2.2.2.1

/-- The inner endpoint of each nonempty band, or the preceding long
mark on a past band. -/
def preparationMark (i : Label) (m : ℕ) : Prop :=
  m = removeEdge i+1 ∨ 0 < i.1 ∧ (m = introEdge i ∨ m = 4*i.1-4)

theorem CutBox.preparation (B : CutBox P V lo hi)
    (H : Chosen (piecesOf P) a f g lo hi K z) :
    let r := itinerary P (factors z)
    ∃ μ : ℝ, 0 < μ ∧ ∀ i s, s/2 ∈ bands K i → preparationMark i (halfMark s) →
      Real.exp (4*μ) < |r.multiplier i s| ∧
      ∀ t : ℝ, |t - Elliptic.tr (r.U i (halfMark s))| ≤ μ →
        2 < |t| ∧ ∀ b : ℝ, 1 ≤ |b| → b+b⁻¹ = t → Real.exp (2*μ) < |b| := by
  obtain ⟨μ,hμ,hg⟩ := growth_margin (prepared H)
  obtain ⟨hremove,hintro,hlong⟩ := B.distinguished H
  refine ⟨μ,hμ,fun i s hs hm => hg i s hs ?_⟩
  rcases hm with h | ⟨hi,h|h⟩ <;> rw [h]
  · exact hremove i
  · exact hintro i hi
  · exact hlong i hi

end Kirchhoff.Weights.Coupled
