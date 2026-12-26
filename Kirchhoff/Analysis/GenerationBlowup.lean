module

public import Kirchhoff.Analysis.FarCut
public import Kirchhoff.Cascade.SelectGrowth
public import Kirchhoff.Slow.EndpointBlock

@[expose] public section

/-!
# From a nominal generation to the physical blow-up theorem

The marked phases, return branches, and durations are those of the same
four vertices. The two ends of each incident edge use its normalized
frequency pair. All choices after continuation are made on this data.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Cascade Cascade.Factors Cascade.MarkTemplates Certificate Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

/-- The continuation already supplies the branch on the whole domain,
including its exact return time at each key. -/
theorem Marks.returnsOn (M : Marks w ε x) :
    CutAssembly.ReturnsOn (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.V M.y M.T M.B :=
  ⟨M.near, M.continuous, M.duration, M.pos, M.section_mem, M.returns,
    fun k hk => ⟨(M.branch k hk).1, (M.branch k hk).2.1⟩⟩

theorem Prepared.endpoint_nonzero (hw : Prepared w ε) (r : Fin 4) (d : Bool) (i : Fin 2) :
    (key (dilation ε) d (Profile.nominal (dilation ε) 1 (18/5) r)).2 i ≠ 0 := by
  rw [← edge_rates, key_rates hw, show (vertexKey ε (phase d r)).2 = _ from freq_key ε _]
  exact ((hw.ready _).positive i).ne'

/-- The nominal edges have prescribed endpoint states and clocks. Their
frames identify the common active axes. All perturbations, signs, periods,
and trial parameters are subsequently chosen by the physical construction. -/
theorem Paired.generation_blowup (D : Paired w ε) (M : Marks w ε D.endpoints)
    (N : ∀ r : Fin 4, CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r)
    (hframe : ∀ r, (N r).b.frame = CutFrame.frame r) :
    GevreyStrengthened (1/2000) (1001/2000) := by
  let _ : Growth := Growth.ofBounds D.choices.grows D.choices.below
  let _ : Speed (dilation ε) := ⟨rfl⟩
  exact CutAssembly.nominal_blowup (by norm_num [Set.mem_Ioc]) (by norm_num [Set.mem_Ioc])
    D.choices.grows one_pos (by norm_num) M.returnsOn N hframe M.isOpen
    D.choices.endpoint_nonzero (M.endpoint_block D)

end Kirchhoff.Slow.Chain.Pattern
