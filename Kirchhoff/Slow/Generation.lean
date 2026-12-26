module

public import Kirchhoff.Slow.NominalSwitches
public import Kirchhoff.Slow.NominalPlanar
public import Kirchhoff.Slow.PhysicalError

@[expose] public section

/-!
# Continued generations at a common detuning

The two matching constructions and the two planar splices use exactly
four marked periodic solutions. The same state and duration functions
continue the common ends of the adjacent families. The initial choices
precede the band width, its finite period and the rounding scale.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Cascade Certificate.Symbolic Filter
open scoped Topology

namespace Paired

variable {w : AllRows} {ε : ℝ} (D : Paired w ε)

theorem edges (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε) (r : Fin 4) :
    M.HasEdge r := by
  fin_cases r
  · exact D.switch_F M he
  · exact D.planar_F M he
  · exact D.switch_G M he
  · exact D.planar_G M he

/-- Nominal physical cuts with their original transport on both sections. -/
theorem nominal_edges :
    ∃ M : Marks w ε D.endpoints,
    ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      M.e = stageSign w ε ∧
      (∀ r, (N r).v = linkSign w ε r) ∧
      (∀ r, (N r).b.frame = CutFrame.frame r) := by
  obtain ⟨M,he⟩ := D.vertices.stage_marks D.choices
  choose N hn hf using fun r => (show ∃ N : CutAssembly.NominalEdge
    (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    N.v = linkSign w ε r ∧ N.b.frame = CutFrame.frame r from D.edges M he r)
  exact ⟨M,N,he,hn,hf⟩

/-- Independent changes of the active frequencies preserve all four
connections. The perturbed marked end data are shared at every vertex. -/
theorem continued :
    ∃ M : Marks w ε D.endpoints,
    ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
      M.e = stageSign w ε ∧
      (∀ r, (N r).v = linkSign w ε r) ∧
      (∀ r, (N r).b.frame = CutFrame.frame r) ∧ CutAssembly.Extends P N := by
  obtain ⟨M,N,he,hn,hf⟩ := D.nominal_edges
  obtain ⟨P,hP⟩ := M.continue_system D.choices N
  exact ⟨M,N,P,he,hn,hf,hP⟩

end Paired

/-- The detuning is taken small only after the finite slow schedules
have been fixed. The error bound holds on all six two-sided sequences. -/
theorem generation (w : AllRows) :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : Paired w ε, D.Accurate B ∧
    ∃ M : Marks w ε D.endpoints,
    ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
      (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
      M.e = Paired.stageSign w ε ∧
      (∀ r, (N r).v = linkSign w ε r) ∧
      (∀ r, (N r).b.frame = CutFrame.frame r) ∧ CutAssembly.Extends P N := by
  obtain ⟨B,hB,h⟩ := paired_precise w
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨D,hD⟩ := hε
  exact ⟨D,hD,D.continued⟩

end Kirchhoff.Slow.Chain.Pattern
