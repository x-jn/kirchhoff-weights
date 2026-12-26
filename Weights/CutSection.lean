module

public import Weights.CutBlock
public import Weights.CutJointBox
public import Weights.SlowPassive

@[expose] public section

/-!
# A simultaneous neighborhood for the full return derivatives

One radius gives the spectral gap for every block of the active
derivatives and for the additional passive tests. The smallness
condition for the weighted variational equation uses the inverse
bound on the same reference orbits.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

def BlockChecks (m : MovingMarks β E B V y T) (a f g : ℝ) (s : Parameters) (δ : ℝ) : Prop :=
  ∀ r d i,
    let A := m.table a r (nominalRates a f g r) d (input a f g r s) i
    Area A ∧ margin δ < |tr A|

theorem blocks_near (X : Four m P)
    (hh : ∀ r d i, (key a d (Profile.nominal a f g r)).2 i ≠ 0)
    (hB : ∀ r d i, MarkedFrames.Block
      (Cut.endpointTable β E a r (pair r) B y d (nominalRates a f g r) i)) :
    ∀ᶠ w : Parameters × ℝ in 𝓝 (center β E,0), BlockChecks m a f g w.1 w.2 := by
  refine eventually_all.mpr fun r => eventually_all.mpr fun d => ?_
  have hn : ∀ i, (anchor a r (pair r) d (nominalRates a f g r)).2 i ≠ 0 := by
    rw [nominalRates,anchor_rates]
    exact hh r d
  have hc : Continuous (fun w : Parameters × ℝ => (input a f g r w.1,w.2)) :=
    ((input_smooth a f g r).continuous.comp continuous_fst).prodMk continuous_snd
  exact (hc.tendsto (center β E,0)).eventually
    (m.table_near ((X r).anchors d) hn (hB r d))

def Occupied (m : MovingMarks β E B V y T) (a f g : ℝ) (s : Parameters) : Prop :=
  ∀ r d i,
    let k := anchor a r (pair r) d (nominalRates a f g r)
    let v := normalized a r (pair r) d (input a f g r s)
    WordTransfer.mode i (m.state k v) ≠ 0

theorem occupied_near (X : Four m P)
    (hn : ∀ r d i, WordTransfer.mode i (y (anchor a r (pair r) d (nominalRates a f g r))) ≠ 0) :
    ∀ᶠ s in 𝓝 (center β E), Occupied m a f g s := by
  refine eventually_all.mpr fun r => eventually_all.mpr fun d => eventually_all.mpr fun i => ?_
  let k := anchor a r (pair r) d (nominalRates a f g r)
  let v := normalized a r (pair r) d ∘ input a f g r
  have hk : k ∈ V := (X r).anchors d
  have hv : ContinuousAt v (center β E) :=
    ((smooth_normalized a r (pair r) d).continuous.comp (input_smooth a f g r).continuous).continuousAt
  have hs := (m.local_return _ hk).self_of_nhds.1.continuousAt.comp_of_eq hv rfl
  have hc : Continuous (WordTransfer.mode i : Pair → Plane) := by unfold WordTransfer.mode; fun_prop
  have he : m.state k (v (center β E)) = y k := (m.agree _ hk).self_of_nhds.1
  have hh : WordTransfer.mode i (m.state k (v (center β E))) ≠ 0 := by rw [he]; exact hn r d i
  exact (hc.continuousAt.comp hs).eventually_ne hh

private theorem reflect_nonzero {z : Pair} {i : Fin 2}
    {u : Fin 2 → ℝ} (hu : u i ^ 2 = 1) (hz : WordTransfer.mode i z ≠ 0) :
    WordTransfer.mode i (reflectPairs u z) ≠ 0 := by
  have he : WordTransfer.mode i (reflectPairs u z) = u i • WordTransfer.mode i z := rfl
  have hn : u i ≠ 0 := by intro h; simp [h] at hu
  rw [he]
  exact smul_ne_zero hn hz

structure SectionRoom (X : Four m P) (δ D : ℝ) : Prop extends JointRoom X δ D where
  dilation : 0 < a
  frame : ∀ r, (P r).b.frame = CutFrame.frame r
  gain : D * (Real.exp δ - 1) < 1
  occupied : ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    Occupied m a f g (q,z)
  blocks : ∀ q ∈ closedBall (β,E) δ, ∀ z ∈ closedBall (1 : Profile.Quad) δ,
    BlockChecks m a f g (q,z) δ

theorem SectionRoom.diagonal (H : SectionRoom X δ D)
    (r : Fin 4) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    let p := input a f g r (q,z)
    let h := nominalRates a f g r
    let b := (P r).b
    ∀ (w : Chart r) (i : Cut.S (pair r false 0)),
      fderiv ℝ (fun v => b.map 0 (p,v)) (m.left (P r) h p) w i =
        m.table a r h false p i (w i) ∧
      fderiv ℝ (fun v => b.map 2 (p,v)) (m.right (P r) h p) w i =
        m.table a r h true p (CutFrame.axis r i) (w i) := by
  intro p h b
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  exact MovingMarks.table_derivatives H.dilation (H.frame r)
    ((X r).continued p hp) ((X r).identified p hp) (fun d => (H.marks _ hq _ hz r d).2.2.1)

/-- Exactly the two prescribed modal pairs are nonzero at every time
on each incident periodic orbit. -/
theorem SectionRoom.support (H : SectionRoom X δ D)
    (r : Fin 4) (d : Bool) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)
    (i : Fin (modes r)) (t : ℝ) :
    let p := input a f g r (q,z)
    let h := nominalRates a f g r
    let Y := m.pointAt a r (pair r) (P r).v d h p
    WordTransfer.mode i (flow q.1 p.2 Y t) ≠ 0 ↔ i ∈ Set.range (pair r d) := by
  intro p h Y
  constructor
  · intro hn
    by_contra hi
    have he : Y.1 i = 0 ∧ Y.2 i = 0 :=
      ⟨liftState_fst_zero _ _ hi,liftState_snd_zero _ _ hi⟩
    have hz' := (flow_pair_zero_iff q.1 p.2 Y i t).mpr he
    exact hn (Prod.ext hz'.1 hz'.2)
  · rintro ⟨j,rfl⟩
    apply WordTransfer.mode_ne
    have hj := reflect_nonzero ((P r).signs d j) (H.occupied q hq z hz r d j)
    simp only [Y,MovingMarks.pointAt,WordTransfer.mode,liftState_fst,liftState_snd]
    exact hj

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {L : Paired w ε} {M : Marks w ε L.endpoints}

theorem nominal_occupied (L : Paired w ε) (M : Marks w ε L.endpoints)
    (r : Fin 4) (i : Fin 2) : WordTransfer.mode i (M.y (vertexKey ε r)) ≠ 0 := by
  have hn := (L.vertices r).nonzero 0
  have h0 : WordTransfer.mode i (Certificate.Physical.initial (L.endpoints r 0)) ≠ 0 := by
    intro he
    fin_cases i
    · exact hn.1.ne' (congrArg Prod.fst he)
    · have hx : (L.endpoints r 0).1 = 0 := congrArg Prod.fst he
      have hv : (L.endpoints r 0).2 = 0 := congrArg Prod.snd he
      rw [hx,hv] at hn
      norm_num at hn
  rw [M.phaseTime_eq]
  exact reflect_nonzero (M.unit r i) (WordTransfer.mode_ne h0 Flight.β (Pattern.freq ε r) (M.phaseTime r))

theorem section_room {P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}
    {m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T} {X : Four m P}
    (H : Room X δ D) (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (ht : NominalTests M P) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ SectionRoom X η D := by
  have ha := zero_lt_one.trans L.choices.grows
  have hh := blocks_near X (fun r d i => by
    rw [← Pattern.edge_rates,Pattern.key_rates L.choices,show (vertexKey ε (phase d r)).2 = _
      from Pattern.freq_key ε _]
    exact ((L.choices.ready _).positive i).ne') (M.endpoint_block L)
  have ho := occupied_near X (fun r d i => by
    rw [anchor_key ha]
    exact nominal_occupied L M (phase d r) i)
  have ho' := (continuous_fst.tendsto (center (1/2000) (1001/2000),(0:ℝ))).eventually ho
  have hs : ∀ᶠ u : Parameters × ℝ in 𝓝 (center (1/2000) (1001/2000),0),
      D * (Real.exp u.2 - 1) < 1 := by
    have hc : Continuous (fun u : Parameters × ℝ => D * (Real.exp u.2 - 1)) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hη',hJ,hA⟩ := joint_room_with H ha (Coupled.nominal_traces M ht) ht.free
    (Q := fun s e => D * (Real.exp e - 1) < 1 ∧ Occupied m (dilation ε) 1 (18/5) s ∧
      BlockChecks m (dilation ε) 1 (18/5) s e)
    (hs.and (ho'.and hh))
  exact ⟨η,hη,hη',hJ,ha,hf,
    (hA _ (mem_closedBall_self hη.le) _ (mem_closedBall_self hη.le)).1,
    fun q hq z hz => (hA q hq z hz).2.1,fun q hq z hz => (hA q hq z hz).2.2⟩

theorem chain_section (M : Marks w ε L.endpoints)
    (P : System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (ht : NominalTests M P) :
    ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
      ∃ η D, SectionRoom X η D := by
  obtain ⟨m,X,δ,D,h⟩ := chain_room M P
  obtain ⟨η,_,_,hη⟩ := section_room h hf ht
  exact ⟨m,X,η,D,hη⟩

end Kirchhoff.Weights.CutReference
