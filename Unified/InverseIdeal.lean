module

public import Weights.InverseCut
public import Damping.ArcsLift

@[expose] public section

/-!
# Coordinates of the two active sections

The layer index selects the retained axes. Only the middle step
changes sides, and the external weight there is exactly one.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.ReturnResidual Cascade.UniformInverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {L : Type} {A : Finset L}
    (e : ι ≃ ↥A) (u : Axis r ≃ Axis k) (n : ℤ)

def low (e : ι ≃ ↥A) (r k : ι) (n : ℤ) : ↥A :=
  if n ≤ 0 then e r else e k

def input (j : Axis r) : ↥A := if n ≤ 0 then e j.val else e (u j).val

def chart (x : Coords r) : Chart ↥A := fun l =>
  if n ≤ 0 then pad r x (e.symm l)
  else pad k ((CutFrame.transport u).symm x) (e.symm l)

theorem chart_input (x : Coords r) (j : Axis r) : chart e u n x (input e u n j) = x j := by
  by_cases hn : n ≤ 0 <;> simp [chart,input,hn]

theorem chart_low (x : Coords r) : chart e u n x (low e r k n) = 0 := by
  by_cases hn : n ≤ 0 <;> simp [chart,low,hn,pad]


omit [Fintype ι] [DecidableEq ι] in
theorem input_ne (j : Axis r) : input e u n j ≠ low e r k n := by
  by_cases hn : n ≤ 0
  · simp [input,low,hn,j.property]
  · simp [input,low,hn,(u j).property]

omit [Fintype ι] [DecidableEq ι] in
theorem input_of_ne {l : ↥A} (hl : l ≠ low e r k n) : ∃ j : Axis r, input e u n j = l := by
  by_cases hn : n ≤ 0
  · have hj : e.symm l ≠ r := fun h => hl (by rw [low,ite_eq_left hn,← h,e.apply_symm_apply])
    exact ⟨⟨e.symm l,hj⟩,by simp [input,hn]⟩
  · have hj : e.symm l ≠ k := fun h => hl (by rw [low,ite_eq_right hn,← h,e.apply_symm_apply])
    exact ⟨u.symm ⟨e.symm l,hj⟩,by simp [input,hn]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem external {α : ℝ} {s : Axis r → Bool} {j : Axis r}
    (hj : Profile.weight α s n j < 1) :
    input e u n j = input e u (n+1) j := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [Profile.weight,Profile.distance] at hj
  by_cases h : n < 0
  · simp [input,h.le,show n+1 ≤ 0 by omega]
  · simp [input,show ¬n ≤ 0 by omega,show ¬n+1 ≤ 0 by omega]

end Kirchhoff.Unified.Stage.Ideal
