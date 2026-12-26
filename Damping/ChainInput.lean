module

public import Kirchhoff.Certificate.Symbolic

@[expose] public section

/-!
# The row-wise signs needed for a passive oscillator
The input rows belong to J. Xu, Kirchhoff blow-up, release 4b330a2 (CC BY 4.0).
This stronger use of the word windows needs no closing equation on the arcs.
-/

noncomputable section
set_option maxRecDepth 8192
namespace Damping.Chain
open Kirchhoff Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic Kirchhoff.Itinerary

def rowC (i : Fin 2) (z : Plane) := Physical.phaseC z (Physical.time z) i
def rowD (i : Fin 2) (z : Plane) := Physical.phaseD z (Physical.time z) i

/-- The signs hold simultaneously for all choices of a point per row.
In particular they apply to a word intersecting a transition. -/
theorem row_signs (h : AllRows) (P : Word) (z : Node → Plane) (hz : Physical.Boxed P z)
    (i : Fin 2) :
    (P.nodes.map fun j => rowC i (z j)).sum < 0 ∧
      0 < (P.nodes.map fun j => rowD i (z j)).sum := by
  have arcs : ∀ j ∈ P.nodes, Physical.ArcBounds j (z j) :=
    fun j hj => h.arc_bounds (hz j hj)
  cases P with
  | a =>
    simp only [Word.nodes] at arcs ⊢
    fin_cases i
    · have t := Table.word_A_f (c := fun j => rowC 0 (z j)) (d := fun j => rowD 0 (z j))
        (fun j hj => (arcs j hj).1) (fun j hj => (arcs j hj).2.1)
      exact ⟨t.C_neg,t.D_pos⟩
    · have t := Table.word_A_g (c := fun j => rowC 1 (z j)) (d := fun j => rowD 1 (z j))
        (fun j hj => (arcs j hj).2.2.1) (fun j hj => (arcs j hj).2.2.2)
      exact ⟨t.C_neg,t.D_pos⟩
  | b =>
    simp only [Word.nodes] at arcs ⊢
    fin_cases i
    · have t := Table.word_B_f (c := fun j => rowC 0 (z j)) (d := fun j => rowD 0 (z j))
        (fun j hj => (arcs j hj).1) (fun j hj => (arcs j hj).2.1)
      exact ⟨t.C_neg,t.D_pos⟩
    · have t := Table.word_B_g (c := fun j => rowC 1 (z j)) (d := fun j => rowD 1 (z j))
        (fun j hj => (arcs j hj).2.2.1) (fun j hj => (arcs j hj).2.2.2)
      exact ⟨t.C_neg,t.D_pos⟩

end Damping.Chain
