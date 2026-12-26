module

public import Weights.CutSection
public import Weights.CutTransfer
public import Weights.CutKernel
public import Weights.CutEnvelope
public import Weights.CutReserve
public import Weights.CutPeriods
public import Weights.SlowConnections

@[expose] public section

/-!
# The reference orbits of one certified generation

The entire choice is made before selecting frequency factors or waiting
times. Every chart admits the same radius at every return. The additional
passive tests, the spectral gaps of the active derivative blocks and the
weighted variational estimate all hold with that radius.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

theorem Room.factor_box (H : Room X δ D) (z : Profile.Quad) :
    z ∈ closedBall (1 : Profile.Quad) δ ↔ ∀ i, z i ∈ Set.Icc (1-δ) (1+δ) := by
  rw [mem_closedBall,dist_pi_le_iff H.positive.le]
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq,Pi.one_apply,abs_le,Set.mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Room.parameters (H : Room X δ D) (ha : 0 < a) (hf : 0 < f) (hg : 0 < g)
    {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    0 < q.1 ∧ 0 < q.2 ∧ (∀ i, 0 < z i) ∧ ∀ r i, 0 < CutReference.rates a f g r z i := by
  have h : ∀ i, 0 < z i := fun i =>
    (sub_pos.mpr H.small).trans_le (((H.factor_box z).mp hz) i).1
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hq
  refine ⟨by linarith only [H.beta,(abs_le.mp hq.1).1],
    by linarith only [H.energy,(abs_le.mp hq.2).1],h,?_⟩
  intro r i
  fin_cases r <;> fin_cases i
  all_goals first
    | exact mul_pos hf (h 0)
    | exact mul_pos hg (h 1)
    | exact mul_pos (mul_pos ha hf) (h 2)
    | exact mul_pos (mul_pos ha hg) (h 3)

structure ReferenceBox (X : Four m P) (δ D : ℝ) : Prop extends SectionRoom X δ D where
  domains : CommonDomains X δ D

theorem SectionRoom.gap (H : SectionRoom X δ D)
    (r : Fin 4) (d : Bool) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)
    (i : Cut.S (pair r d 0)) :
    Separated (m.table a r (nominalRates a f g r) d (input a f g r (q,z)) i) δ := by
  obtain ⟨hu,ht⟩ := H.blocks q hq z hz r d i
  exact ⟨hu,hu.saddle_of_trace ((margin_lower _).trans_lt ht),
    fun _ hv _ he => eigen_gap hu ht hv he⟩

theorem SectionRoom.variational (H : SectionRoom X δ D)
    (r : Fin 4) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)
    (ξ : ℤ → Chart r) (hb : ∃ C, ∀ i : ℤ, Real.exp (-δ * |(i:ℝ)|) * ‖ξ i‖ ≤ C)
    (he : let p := input a f g r (q,z)
      ∀ i, ξ (i+1) = fderiv ℝ (fun w => (P r).b.map (Cut.tag i) (p,w)) ((X r).x p i) (ξ i)) :
    ξ = 0 :=
  H.toJointRoom.toRoom.zero_variation H.gain r hq hz ξ hb he

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

theorem refine_box {w : AllRows} {ε : ℝ} {L : Paired w ε} {M : Marks w ε L.endpoints}
    {P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    (H : Room X δ D) (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (ht : NominalTests M P) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ ReferenceBox X η D := by
  obtain ⟨σ,hσ,hσ',hd⟩ := H.common_domains
  obtain ⟨η,hη,hη',hJ⟩ := section_room (H.shrink hσ hσ') hf ht
  refine ⟨η,hη,hη'.trans hσ',hJ,?_⟩
  intro r s hs u hu
  exact (hd r s (closedBall_subset_closedBall hη' hs) u
    (closedBall_subset_closedBall hη' hu)).mono le_rfl hη.le hη' hη' hη' hη'

theorem reference_box {w : AllRows} {ε : ℝ} {L : Paired w ε} (M : Marks w ε L.endpoints)
    (P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (ht : NominalTests M P) :
    ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
      ∃ η D, ReferenceBox X η D := by
  obtain ⟨m,X,δ,D,h⟩ := chain_room M P
  obtain ⟨η,_,_,hη⟩ := refine_box h hf ht
  exact ⟨m,X,η,D,hη⟩

end Kirchhoff.Weights.CutReference

namespace Kirchhoff.Weights

open Filter Modal Modal.Mark Cascade Slow Slow.Chain Slow.Chain.Pattern
open Certificate (allRows)
open Paired (ordering)
open scoped Topology

set_option maxRecDepth 4096 in
/-- The four compact reference charts extend precisely the nominal
cuts of the certified chain, with the original time phase retained. -/
theorem certified_references :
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
        (∃ t, start (Cut.params (1/2000) (1001/2000) (rates ε 0), (N 0).x 0) =
          flow Flight.β (TripleFlight.freq (ordering .F) (ArcWord.side .F) (offset .F) ε)
            (TripleFlight.initial (ordering .F) (ArcWord.side .F) ε (D.value .F .connecting 0)) t) ∧
        ∃ m : CutReference.MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T,
        ∃ X : CutReference.Four m P, ∃ μ C, CutReference.ReferenceBox X μ C := by
  obtain ⟨B,hB,h⟩ := certified_connections_with_tests
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨h₀,h₁,h₂,D,hD,hl,M,N,P,he,hn,hf,hP,ht,hF⟩ := hε
  have hr : ∀ r, (P r).b.frame = CutFrame.frame r := fun r => by rw [(hP r).1,hf]
  exact ⟨h₀,h₁,h₂,D,hD,hl,M,N,P,he,hn,hf,hP,ht,hF,CutReference.reference_box M P hr ht⟩

end Kirchhoff.Weights
