module

import Solution

open Kirchhoff Kirchhoff.Weights Filter Modal Hyperbolic Cascade Slow Slow.Chain Slow.Chain.Pattern
open Kirchhoff.Certificate (allRows)
open scoped Topology

set_option maxRecDepth 4096

theorem same_chain_tests :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ D : Paired allRows ε, HyperbolicLinks D ∧
      ∃ M : Marks allRows ε D.endpoints,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        NominalTests M P ∧
        Saddle (NominalTests.monodromy M 0 (dilation ε * (18/5))) ∧
        Saddle (NominalTests.monodromy M 1 (dilation ε * (18/5))) ∧
        ∀ v : Plane, v ≠ 0 → ∀ a : ℝ, NominalTests.monodromy M 2 1 v ≠ a • v := by
  obtain ⟨_,_,h⟩ := certified_connections_with_tests
  filter_upwards [h] with ε hε
  obtain ⟨_,_,_,D,_,hD,M,_,P,_,_,_,_,hT,_⟩ := hε
  exact ⟨D,hD,M,P,hT,hT.left_saddle,hT.right_saddle,fun _ hv => hT.next_elliptic hv⟩

#print axioms Kirchhoff.Weights.certified_connections_with_tests
#print axioms Kirchhoff.Weights.NominalTests.no_solution
#print axioms same_chain_tests
#print axioms Kirchhoff.Weights.Coupled.chain_factors
