module

public import Weights.SlowGeneration
public import Weights.SlowWitness
public import Kirchhoff.CertifiedConnections

@[expose] public section

/-!
# The certified chain and its extra passive tests

This strengthens the conclusion of Kirchhoff.Slow.Chain.Pattern.certified_connections.
All six trajectories, the four marks, the four nominal edges and their
continuations are chosen together, for each sufficiently small detuning.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Modal Modal.Mark Cascade Slow Slow.Chain Slow.Chain.Pattern
open Certificate (allRows)
open Paired (ordering)
open scoped Topology

set_option maxRecDepth 4096

theorem certified_connections_with_tests :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18/5 ∧
      ∃ D : Paired allRows ε, D.Accurate B ∧ HyperbolicLinks D ∧
      ∃ M : Marks allRows ε D.endpoints,
      ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
        (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        M.e = Paired.stageSign allRows ε ∧
        (∀ r, (N r).v = linkSign allRows ε r) ∧
        (∀ r, (N r).b.frame = CutFrame.frame r) ∧
        CutAssembly.Extends P N ∧ NominalTests M P ∧
        ∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
          flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
            (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨B,hB,hs⟩ := generation_with_tests allRows
  refine ⟨B,hB,?_⟩
  filter_upwards [hs] with ε hε
  obtain ⟨D,hD,hc⟩ := hε
  exact ⟨D.choices.positive,D.choices.grows,D.choices.below,D,hD,hyperbolic_links D,hc⟩

end Kirchhoff.Weights
