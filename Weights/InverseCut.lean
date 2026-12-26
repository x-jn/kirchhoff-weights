module

public import Kirchhoff.Cascade.CutEstimates
public import Kirchhoff.Cascade.CutFrame
public import Kirchhoff.Cascade.CutProfile
public import Weights.InverseSource

@[expose] public section

/-!
# Exact homogeneous rows in the physical slot order

A return on the receiving side first changes the chart by the inverse
frame. Its matrix therefore uses the corresponding receiving axis.
Both matrices are smooth in all parameters, including the energy.
The middle flight is treated separately with ordinary weights.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    (b : Cut r k) (u : Axis r ≃ Axis k)

/-- The middle entry is unused. In particular it never imposes a
homogeneous representation of the physical flight. -/
def rowTransfer : Fin 3 → Axis r → Base ι → Coords r → Inverse.Transfer
  | 0 => fun j p => idealMatrix b.left p j
  | 1 => fun _ _ _ => 0
  | _ => fun j p z => idealMatrix b.right p (u j) (b.frame.symm z)

theorem rowTransfer_smooth {i : Fin 3} {w : Params r} (hw : w ∈ b.source i)
    (j : Axis r) :
    ContDiffAt ℝ ∞ (Function.uncurry (rowTransfer b u i j)) w := by
  fin_cases i
  · exact smooth_transfer (a := b.left) hw.1 j
  · exact contDiffAt_const
  · exact (smooth_transfer (a := b.right) (w := b.target w) hw.1 (u j)).comp w
      b.smooth_target.contDiffAt

theorem rowTransfer_return (hf : b.frame = CutFrame.transport u) {i : Fin 3} (hi : i ≠ 1)
    (j : Axis r) (p : Base ι) (z : Coords r) :
    b.map i (p,z) j = rowTransfer b u i j p z (z j) := by
  fin_cases i
  · exact flight_matrix b.left p j z
  · exact (hi rfl).elim
  · change b.frame (b.right.flight p (b.frame.symm z)) j =
      idealMatrix b.right p (u j) (b.frame.symm z) (z j)
    rw [hf,CutFrame.transport_apply,flight_matrix,CutFrame.transport_symm_apply,
      Equiv.symm_apply_apply]


theorem rowTransfer_weight (hf : b.frame = CutFrame.transport u) (s : Axis r → Bool)
    (α : ℝ) (n : ℤ) (j : Axis r)
    (hj : UniformInverse.Profile.weight α s n j < 1) (p : Base ι) (z : Coords r) :
    b.F p n z j = rowTransfer b u (tag n) j p z (z j) := by
  apply rowTransfer_return b u hf
  intro hn
  have hn' : n = 0 := by
    unfold tag at hn
    split at hn
    · contradiction
    split at hn
    · assumption
    · contradiction
  subst n
  simp [UniformInverse.Profile.weight,UniformInverse.Profile.distance] at hj

end Kirchhoff.Weights.Inverse
