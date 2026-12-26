module

public import Weights.SlowPaired
public import Weights.SlowTests

@[expose] public section

/-!
# One continued generation with the three extra passive tests

The cut equality identifies a translated point of the physical connecting
trajectory of the paired solution. It is kept in the conclusion so that
later selections do not have to infer it from endpoint data.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Modal Modal.Mark Cascade Slow Slow.Chain Slow.Chain.Pattern
open Certificate.Symbolic (AllRows)
open Paired (ordering)
open scoped Topology

set_option maxRecDepth 4096

theorem generation_with_tests (w : AllRows) :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ D : Paired w ε, D.Accurate B ∧
      ∃ M : Marks w ε D.endpoints,
      ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
        (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        M.e = Paired.stageSign w ε ∧
        (∀ r, (N r).v = linkSign w ε r) ∧
        (∀ r, (N r).b.frame = CutFrame.frame r) ∧
        CutAssembly.Extends P N ∧ NominalTests M P ∧
        ∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
          flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
            (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t := by
  obtain ⟨B,hB,hs⟩ := WordTransfer.paired_covered w
  refine ⟨B,hB,?_⟩
  filter_upwards [hs] with ε hε
  obtain ⟨D,hD,hu⟩ := hε
  obtain ⟨M,N,P,he,hn,hf,hP,t,heq⟩ := continued_on_F D
  exact ⟨D,hD,M,N,P,he,hn,hf,hP,⟨hu.left M, hu.right M, hu.elliptic M,
    continued_noDecay_on_F D hP heq hu.free⟩, t, heq⟩

end Kirchhoff.Weights
