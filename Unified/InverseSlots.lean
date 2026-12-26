module

public import Unified.StageSlot

@[expose] public section

/-!
# The finite set of passive sides

Each external pair contributes two sides, one for its past and one
for its future. A planar edge contributes none.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Passive.Slot

open Cascade.UniformInverse (Layout)
open scoped Classical

variable {K : Type} {S : K → Type} {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}

def equiv : (Σ e, {j : S (m.kind e) // j ≠ I (m.kind e)} × Bool) ≃ Slot m I where
  toFun x := ⟨x.1,x.2.1.val,x.2.1.property,x.2.2⟩
  invFun i := ⟨i.edge,⟨i.pair,i.external⟩,i.future⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [∀ k, Fintype (S k)] : Fintype (Slot m I) := Fintype.ofEquiv _ equiv

end Kirchhoff.Unified.Stage.Passive.Slot
