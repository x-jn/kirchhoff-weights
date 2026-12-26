module

public import Weights.FactorsResult
public import Weights.FactorsUnits
public import Weights.FactorsWidth
public import Weights.FactorsString
public import Weights.FactorsProjection
public import Weights.FactorsRate
public import Weights.FactorsReturn
public import Weights.FactorsEndpoints
public import Weights.FactorsSampling
public import Weights.FactorsOperators
public import Weights.FactorsTail
public import Weights.FactorsCertified
public import Weights.SlowConnections

@[expose] public section

/-!
# The certified chain with correlated periodic factors

The certified witnesses are chosen once. The compact frequency box and
the neighborhood in the two physical parameters are fixed before K, p
and the eventual choice of scale. See Coupled.frequency_lemma for the
explicit tests and the identity of the ideal normalized coefficients.
Chosen.rounded_schedule and Chosen.spectral_packets specialize the
choice to the positive sine spectrum and to relatively dense spectra.
Coupled.itinerary_steps and Coupled.itinerary_limits identify the
one-step matrices used in the perturbation bounds.
The companion theorem certified_prepared includes the moving
references on a joint neighborhood and the signed linear inverse.
-/

noncomputable section
namespace Kirchhoff.Weights

open Slow Slow.Chain Slow.Chain.Pattern Cascade
open Certificate (allRows)
open Cascade.Factors Filter Topology Set Coupled

set_option maxRecDepth 4096 in
/-- The same continued chain works in every band. The physical
parameters may range in the compact neighborhood Q for the common
mean identity. The factor choice is simultaneous for all labels
and independent of the cutoff. -/
theorem certified_factors :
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
        ∃ (F : (M.B 0).Family) (Q : Set Coupled.Physical) (X : Set ℝ),
          LongFamily M F Q X ∧
          ∃ L U lo hi : ℝ, CutBox P M.V L U ∧ CutBox P M.V lo hi ∧
            Icc lo hi ⊆ X ∧ Icc lo hi ⊆ Ioo L U ∧
            (∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x*y ∈ Ioo L U) ∧
            ∀ K (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p,
              Chosen (piecesOf P) (dilation ε) 1 (18/5) lo hi K z ∧
              Function.Periodic (χ z) p ∧ Real.exp (z none) ∈ X ∧
              (∀ j, χ z j ∈ X ∧ Real.exp (z none) * χ z j ∈ X) ∧
              PassiveRoute.Prepared (itinerary P (Coupled.factors z)) K := by
  obtain ⟨B,hB,hs⟩ := certified_connections_with_tests
  refine ⟨B,hB,?_⟩
  filter_upwards [hs] with ε hε
  obtain ⟨hε,ha,hg,D,hD,hlinks,M,N,P,he,hn,hf,hP,h,_⟩ := hε
  obtain ⟨F,Q,X,hL⟩ := long_family M
  exact ⟨hε,ha,hg,D,hD,hlinks,M,N,P,he,hn,hf,hP,h,F,Q,X,hL,chain_factors h hL.factors⟩

end Kirchhoff.Weights
