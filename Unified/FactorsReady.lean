module

public import Unified.FactorsChoice
public import Weights.FactorsCertified
public import Weights.CutCertified

@[expose] public section

/-!
# One choice of active inverse, old reference and selector

The quantified detuning comes with the full certified chain. The
rate is then allowed to vary on a punctured right neighborhood,
before any band width, period or physical displacement is specified.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade
open Certificate (allRows)
open Cascade.Factors Filter Topology Set Metric
open Weights Weights.Coupled
open Weights.CutReference (MovingMarks Four ReferenceBox rates)

set_option maxRecDepth 4096 in
theorem certified_choices :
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
        ∃ δ A : ℝ, ReferenceBox X δ A ∧
        ∃ F : (M.B 0).Family, ∃ r C d D₀ lo hi : ℝ,
          0 < r ∧ r < δ/2 ∧ 1 < C ∧
          LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
          Matches M F m (closedBall anchor r) (closedBall 1 r) ∧
          CutAssembly.Bounds P d D₀ ∧ CutBox P M.V lo hi ∧ Icc lo hi ⊆ closedBall 1 r ∧
          ∀ᶠ ν in 𝓝[>] (0:ℝ), 0 < ν ∧ ν < δ ∧
          ∀ K p : ℕ, ∀ [NeZero p], 1 ≤ K → 2*K+6 < p → ∃ z : Param p,
            let a := dilation ε
            let b := factors z
            let Q := closedBall anchor r
            let R := reference F Q a z
            ChainChoice P X F Q lo hi ν K z ∧ R.Regular C ∧
            (∀ q : Q, ∀ j, let t := Profile.factors b j
              nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
              nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q) ∧
            (∀ ξ : ℝ, 0 < ξ → ξ ≤ ν →
              CutAssembly.selectedFamily P M.B d D₀ ξ b hf ∧
              Inverse.SignedEstimate P M.B b hf ξ) ∧
            ∀ L : ℝ, ∀ᶠ c : ℝ in atTop, ∀ w : Label → ℝ,
              (∀ i, |w i - c * Ω a 1 (18/5) b i| ≤ L) →
                ∀ j, actualQuad a 1 (18/5) w c j ∈ closedBall (1 : Profile.Quad) δ := by
  obtain ⟨B,hB,hs⟩ := certified_references
  refine ⟨B,hB,?_⟩
  filter_upwards [hs,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε hsmall
  obtain ⟨he,ha,_,D,hD,hl,M,N,P,heq,hn,hb₀,hP,ht,_,m,X,δ,A,H⟩ := hε
  have h₂ : dilation ε < 2 := by unfold dilation; nlinarith [hsmall.2]
  have hf : ∀ r, (P r).b.frame = CutFrame.frame r :=
    fun r => by rw [(hP r).1,hb₀]
  have hroom := H.toSectionRoom.toJointRoom.toRoom
  obtain ⟨F,r,C,d,D₀,μ,lo,hi,hr,hrδ,hC,hμ,hμδ,L,hM,hb,hbox,hx,hz⟩ :=
    prepared_family ht hf m hroom.positive
  refine ⟨he,ha,h₂,D,hD,hl,M,N,P,heq,hn,hP,ht,hf,m,X,δ,A,H,
    F,r,C,d,D₀,lo,hi,hr,hrδ,hC,L,hM,hb,hbox,hx,?_⟩
  have hhalf := hx.trans (closedBall_subset_closedBall hrδ.le)
  have hfull := hhalf.trans (closedBall_subset_closedBall (half_le_self hroom.positive.le))
  filter_upwards [Ioo_mem_nhdsGT hμ,choices_before_width hroom hbox L hx hfull]
    with ν hν hc
  refine ⟨hν.1,hν.2.trans hμδ,?_⟩
  intro K p hp hK hsize
  obtain ⟨z,HZ,hR,_,hj,_,hI⟩ := hz K p hsize
  refine ⟨z,hc K p hK z HZ,hR,hj,?_,
    fun _ => actual_quad HZ hroom.positive hhalf⟩
  intro ξ hξ hle
  have hw := hI ξ hξ (hle.trans hν.2.le)
  exact ⟨hw,Inverse.signed_inverse ha.le hξ hw⟩

end Kirchhoff.Unified.Select
