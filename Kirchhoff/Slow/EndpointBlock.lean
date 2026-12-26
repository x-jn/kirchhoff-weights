module

public import Kirchhoff.Cascade.FourMargins
public import Kirchhoff.Slow.VertexBlocks

@[expose] public section

/-!
# Nominal endpoint blocks of all four active connections

The clock at the second end of the fourth edge is the new generation's
clock. The supported point used by the compact margin construction is
the point of the continued physical mark in exactly that clock.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Marks

open Cascade Cascade.MarkTemplates Cascade.Factors Certificate Certificate.Symbolic
open Modal Modal.Mark Planar

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

theorem supportPoint_rates (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    Cut.supportPoint (1/2000) (1001/2000) (dilation ε) r (CutAssembly.pair r) M.y d (rates ε r) =
      atSection (1/2000) (1001/2000) (freq ε (phase d r)) (M.physical (phase d r)) := by
  dsimp only [Cut.supportPoint]
  rw [key_rates hw, M.physical_eq,
    show (vertexKey ε (phase d r)).2 = _ from freq_key ε (phase d r)]

/-- This is the nominal hypothesis for simultaneous compact margins.
All four edges use their own physical dimension. -/
theorem endpoint_block (D : Paired w ε) (M : Marks w ε D.endpoints)
    (r : Fin 4) (d : Bool) (i : Cut.S (CutAssembly.pair r d 0)) :
    MarkedFrames.Block (Cut.endpointTable (1/2000) (1001/2000) (dilation ε)
      r (CutAssembly.pair r) M.B M.y d (rates ε r) i) := by
  rw [Cut.endpointTable, M.supportPoint_rates D.choices r d]
  exact M.modalBlock_hyperbolic D r d i

end Kirchhoff.Slow.Chain.Pattern.Marks
