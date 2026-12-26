module

public import Kirchhoff.Slow.VertexReturns
public import Kirchhoff.Slow.MarkedPassive

@[expose] public section

/-!
# Hyperbolicity on the nominal edge sections

The common internal derivative and the passive derivative of the absent
oscillator give the two possible blocks. Both have unit area and strict
hyperbolic trace at each actual marked return of the four-edge itinerary.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Marks

open Cascade Cascade.MarkTemplates Certificate Certificate.Symbolic Modal Modal.Mark Set

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (M : Marks w ε D.endpoints)

theorem modalBlock_hyperbolic (r : Fin 4) (d : Bool)
    (l : {l // l ≠ inclusion d r 0}) :
    let i := phase d r
    let q := atSection (1/2000) (1001/2000) (freq ε i) (M.physical i)
    MarkedFrames.Block ((M.B i).modalBlock (inclusion d r) q (rates ε r)
      (dilation ε ^ MarkTemplates.offset d r) ⟨1, by decide⟩ l) := by
  intro i q
  obtain ⟨hsrc, ht, _, _⟩ := M.nominal_return i
  have hf : ∀ j, q.1.2 j ≠ 0 := fun j => ((D.choices.ready i).positive j).ne'
  have hi : ∀ j : {k : Fin 2 // k ≠ 0}, j = ⟨1, by decide⟩ := by
    rintro ⟨j,hj⟩
    fin_cases j <;> first | rfl | exact absurd rfl hj
  have hone : reflectPairs 1 (M.physical i) = M.physical i := by ext j <;> simp [reflectPairs]
  have hsa : Hyperbolic.Saddle ((M.B i).internalBlock q ⟨1, by decide⟩) := by
    have h := M.signed_saddle D.vertices D.choices i (u := 1) (by simp) rfl (b := M.B i)
      (by rw [hone]; exact hsrc) (by rw [hone]; exact ht)
    rw [hone] at h
    exact h
  have hpos : 0 < (M.B i).time q :=
    (M.pos _ (mem_of_mem_nhds (M.near i))).trans_eq ((M.nominal i).1.trans ht.symm)
  refine (M.B i).modalBlock_hyperbolic (inclusion d r) (p := q)
    (H := rates ε r) (a := dilation ε ^ MarkTemplates.offset d r)
    hsrc hf ⟨1, by decide⟩ hi hsa hpos.le ?_ l
  intro j hj
  have hout := M.outside_trace D r d (u := 1) (by simp) j hj
  have hz : Modal.Mark.start q = M.physical i := lift_read (M.physical_mem i)
  have ht' : (M.B i).time q = fullTime (freq ε i) (D.endpoints i) (hits w ε i) := ht
  rw [hz, ht']
  dsimp only at hout
  have h1 : reflectPairs 1 (M.physical (phase d r)) = M.physical (phase d r) := hone
  rw [h1] at hout
  exact hout

end Kirchhoff.Slow.Chain.Pattern.Marks
