module

public import Kirchhoff.Certificate.Certified
public import Kirchhoff.Slow.Generation
public import Kirchhoff.Slow.PairedTraces
public import Kirchhoff.Slow.PairedSplit

@[expose] public section

/-!
# The four connections with the certified coefficients

One detuning governs the six two-sided sequences. The two connecting
orbits in three modes have transverse traces on the actual section.
Together with the two planar splices they yield the prescribed cuts
and their continuations. No interval or matching hypotheses are inputs.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Filter Cascade Certificate Estimate Endpoint WordSolvers
open scoped Topology

set_option maxRecDepth 4096

variable {ε : ℝ}

/-- Hyperbolicity is tested on the doubled end words. The transverse
traces are those of the unmodified first returns at every hit. -/
def HyperbolicLinks (D : Paired allRows ε) : Prop :=
  (∀ j, D.Transverse j ∧
    Split (product (physicalJac (D.solution j) .issuer) (2 * Paired.pastHits j)) ∧
    Split (product (physicalJac (D.solution j) .receiver) (2 * Paired.futureHits allRows ε j))) ∧
  (∃! z, Joined allRows ε .F (freq ε 1) (D.endpoints 1) z (D.endpoints 2)) ∧
  (∃! z, Joined allRows ε .G (freq ε 3) (D.endpoints 3) z (D.endpoints 0))

theorem hyperbolic_links (D : Paired allRows ε) : HyperbolicLinks D :=
  ⟨fun j => ⟨D.transverse j,D.issuer_split j,D.receiver_split j⟩,
    D.vertices.planar_links D.choices⟩

/-- The estimate is uniform as the detuning decreases. The parameters
of the continued cuts are chosen separately at each positive detuning.
The energy and the additive stiffness are constant throughout. -/
theorem certified_connections :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18/5 ∧
      ∃ D : Paired allRows ε, D.Accurate B ∧ HyperbolicLinks D ∧
      ∃ M : Marks allRows ε D.endpoints,
      ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
        (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        M.e = Paired.stageSign allRows ε ∧
        (∀ r, (N r).v = linkSign allRows ε r) ∧
        (∀ r, (N r).b.frame = CutFrame.frame r) ∧ CutAssembly.Extends P N := by
  obtain ⟨B,hB,h⟩ := generation allRows
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨D,hD,hc⟩ := hε
  exact ⟨D.choices.positive,D.choices.grows,D.choices.below,D,hD,hyperbolic_links D,hc⟩

end Kirchhoff.Slow.Chain.Pattern
