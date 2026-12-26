module

public import Weights.FactorsFamily
public import Weights.CutJointBox
public import Weights.InverseCertified

@[expose] public section

/-!
# A common certified choice for the moving and passive problems

The cut neighborhood, old-mode period bound, and rate are all fixed
before the band. One can still decrease the rate of the active
inverse after the passive test frequencies have been chosen.
-/

noncomputable section
namespace Kirchhoff.Weights

open Slow Slow.Chain Slow.Chain.Pattern Cascade
open Certificate (allRows)
open Cascade.Factors Filter Topology Set Metric Coupled
open CutReference (MovingMarks Four JointRoom rates)

set_option maxRecDepth 4096 in
theorem certified_prepared :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ 1 < dilation ε ∧ dilation ε < 2 ∧
      ∃ D : Paired allRows ε, D.Accurate B ∧ HyperbolicLinks D ∧
      ∃ M : Marks allRows ε D.endpoints,
      ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
        (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        M.e = Paired.stageSign allRows ε ∧
        (∀ r, (N r).v = linkSign allRows ε r) ∧
        CutAssembly.Extends P N ∧ NominalTests M P ∧
        ∃ hf : ∀ r, (P r).b.frame = CutFrame.frame r,
        ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
        ∃ δ A : ℝ, JointRoom X δ A ∧
        ∃ F : (M.B 0).Family, ∃ r C d D₀ μ lo hi : ℝ,
          0 < r ∧ r < δ/2 ∧ 1 < C ∧ 0 < μ ∧ μ < δ ∧
          LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
          Matches M F m (closedBall anchor r) (closedBall 1 r) ∧
          CutAssembly.Bounds P d D₀ ∧ CutBox P M.V lo hi ∧ Icc lo hi ⊆ closedBall 1 r ∧
          ∀ K p : ℕ, ∀ [NeZero p], 2*K+6 < p → ∃ z : Param p,
            let a := dilation ε
            let b := Coupled.factors z
            let Q := closedBall anchor r
            let R := reference F Q a z
            let T := itinerary P b
            Chosen (piecesOf P) a 1 (18/5) lo hi K z ∧
            R.Regular C ∧ PassiveRoute.Prepared T K ∧
            (∀ q : Q, ∀ j, let t := Profile.factors b j
              nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
              nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q) ∧
            (∀ i s, s/2 ∈ bands K i → preparationMark i (halfMark s) →
              Real.exp (4*μ) < |T.multiplier i s|) ∧
            ∀ ν : ℝ, 0 < ν → ν ≤ μ →
              CutAssembly.selectedFamily P M.B d D₀ ν b hf ∧
              Inverse.SignedEstimate P M.B b hf ν := by
  obtain ⟨B,hB,hs⟩ := certified_connections_with_tests
  refine ⟨B,hB,?_⟩
  filter_upwards [hs,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε hsmall
  obtain ⟨he,ha,_,D,hD,hl,M,N,P,heq,hn,hf,hP,ht,_⟩ := hε
  have h₂ : dilation ε < 2 := by unfold dilation; nlinarith [hsmall.2]
  have hframe : ∀ r, (P r).b.frame = CutFrame.frame r :=
    fun r => by rw [(hP r).1,hf]
  obtain ⟨m,X,δ,A,H⟩ := CutReference.chain_tests M P ht
  obtain ⟨F,r,C,d,D₀,μ,lo,hi,hr,hrδ,hC,hμ,hμδ,L,hM,hb,hbox,hx,hz⟩ :=
    prepared_family ht hframe m H.positive
  refine ⟨he,ha,h₂,D,hD,hl,M,N,P,heq,hn,hP,ht,hframe,m,X,δ,A,H,
    F,r,C,d,D₀,μ,lo,hi,hr,hrδ,hC,hμ,hμδ,L,hM,hb,hbox,hx,?_⟩
  intro K p hp hsize
  obtain ⟨z,hz,hR,hT,hj,hg,hs'⟩ := hz K p hsize
  refine ⟨z,hz,hR,hT,hj,hg,?_⟩
  intro ν hν hle
  have h := hs' ν hν hle
  exact ⟨h,Inverse.signed_inverse ha.le hν h⟩

end Kirchhoff.Weights
