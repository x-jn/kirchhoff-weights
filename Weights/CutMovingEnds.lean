module

public import Weights.CutMovingMarks
public import Kirchhoff.Dynamics.MarkEmbedding
public import Kirchhoff.Dynamics.SignedPhase

@[expose] public section

/-!
# Supported endpoints in the actual cut coordinates

The anchor key selects the chart. The varying frequency is read from
the current active modes. A single clock factor accounts for the final
transition into the next generation.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Modal Modal.Mark Cascade Cascade.MarkTemplates
open scoped ContDiff Topology

variable {ι : Type} {β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ}

def anchor (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι) (d : Bool) (h : ι → ℝ) : Key :=
  key a d (Cut.edge r j h)

def normalized (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι) (d : Bool)
    (p : Cut.Base ι) : Settings (Fin 2) :=
  (p.1,(anchor a r j d p.2).2)

theorem normalized_freq (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι) (d : Bool)
    (p : Cut.Base ι) (i : Fin 2) :
    (normalized a r j d p).2 i = (a ^ offset d r)⁻¹ * p.2 (j d i) := by
  rw [Cut.endpoint_edge r j p.2 d i]
  rfl

theorem smooth_normalized [Fintype ι] (a : ℝ) (r : Fin 4)
    (j : Bool → Fin 2 ↪ ι) (d : Bool) :
    ContDiff ℝ ∞ (normalized a r j d) := by
  have he : normalized a r j d = fun p => (p.1,fun i => (a ^ offset d r)⁻¹ * p.2 (j d i)) :=
    funext fun p => Prod.ext rfl (funext (normalized_freq a r j d p))
  rw [he]
  fun_prop

namespace MovingMarks

variable (m : MovingMarks β E B V y T)

def pointAt (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι)
    (v : Bool → Fin 2 → ℝ) (d : Bool) (h : ι → ℝ) (p : Cut.Base ι) : State ι :=
  liftState (j d) (reflectPairs (v d) (m.state (anchor a r j d h) (normalized a r j d p)))

def timeAt (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι)
    (d : Bool) (h : ι → ℝ) (p : Cut.Base ι) : ℝ :=
  m.period (anchor a r j d h) (normalized a r j d p) / a ^ offset d r

def coord (a : ℝ) (r : Fin 4) (j : Bool → Fin 2 ↪ ι)
    (v : Bool → Fin 2 → ℝ) (d : Bool) (h : ι → ℝ) (p : Cut.Base ι) : Coords (j d 0) :=
  read (j d 0) (m.pointAt a r j v d h p)

variable {a : ℝ} {r : Fin 4} {j : Bool → Fin 2 ↪ ι} {d : Bool} {h : ι → ℝ}
    {v : Bool → Fin 2 → ℝ}

/-- Agreement on the original slice holds throughout a neighborhood in
frequency space, including both the state and the physical period. -/
theorem agree_end (v : Bool → Fin 2 → ℝ) (hk : anchor a r j d h ∈ V) :
    ∀ᶠ H in 𝓝 h,
      m.pointAt a r j v d h ((β,E),H) = Cut.markedState a r j y v d H ∧
      m.timeAt a r j d h ((β,E),H) = Cut.markedTime a r j T d H := by
  have hc : Continuous (fun H => (anchor a r j d H).2) :=
    ((continuous_key a d).comp (Cut.continuous_edge r j)).snd
  filter_upwards [(hc.tendsto h).eventually (m.agree _ hk)] with H he
  have hy : m.state (anchor a r j d h) (normalized a r j d ((β,E),H)) =
      y (anchor a r j d H) := he.1
  have ht : m.period (anchor a r j d h) (normalized a r j d ((β,E),H)) =
      T (anchor a r j d H) := he.2
  rw [pointAt, timeAt, hy, ht]
  exact ⟨rfl,rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem smooth_end (v : Bool → Fin 2 → ℝ) (hk : anchor a r j d h ∈ V) :
    ContDiffAt ℝ ∞ (m.coord a r j v d h) ((β,E),h) ∧
    ContDiffAt ℝ ∞ (m.timeAt a r j d h) ((β,E),h) := by
  have hn := (smooth_normalized a r j d).contDiffAt (x := ((β,E),h))
  obtain ⟨hy,ht,_⟩ := (m.local_return _ hk).self_of_nhds
  constructor
  · change ContDiffAt ℝ ∞ (fun p => read (j d 0) (m.pointAt a r j v d h p)) ((β,E),h)
    simp only [pointAt, read_liftState]
    exact (includeCoords (j d) 0).contDiff.contDiffAt.comp _
      ((contDiff_read 0 ∞).contDiffAt.comp _
        ((Nearby.SignedPhase.contDiff_reflect (v d)).contDiffAt.comp _
          (hy.comp (f := normalized a r j d) ((β,E),h) hn)))
  · exact (ht.comp (f := normalized a r j d) ((β,E),h) hn).div_const (a ^ offset d r)

omit [Fintype ι] [DecidableEq ι] in
include m in
private theorem orientation (hk : anchor a r j d h ∈ V)
    (hv : v d 0 ^ 2 = 1) (hp : 0 < (Cut.markedState a r j y v d h).2 (j d 0)) :
    v d 0 = 1 := by
  rcases sq_eq_one_iff.mp hv with he | he
  · exact he
  have hz := (m.local_return _ hk).self_of_nhds.2.2.section_mem.2.1
  have h0 := (m.agree _ hk).self_of_nhds.1
  rw [h0] at hz
  simp only [Cut.markedState, signedState, liftState_snd, reflectPairs, he, neg_one_mul] at hp
  exact ((neg_neg_of_pos hz).not_ge hp.le).elim

omit [DecidableEq ι] in
private theorem section_period (hv : ∀ i, v d i ^ 2 = 1) (hf : v d 0 = 1)
    {p : Cut.Base ι}
    (hm : MarkAt (B (anchor a r j d h).1) (normalized a r j d p)
      (m.state (anchor a r j d h) (normalized a r j d p))
      (m.period (anchor a r j d h) (normalized a r j d p))) :
    m.pointAt a r j v d h p ∈ sectionSet p.1.1 p.1.2 (j d 0) ∧
    Function.Periodic (flow p.1.1 p.2 (m.pointAt a r j v d h p)) (m.timeAt a r j d h p) := by
  constructor
  · have hs := SignLifts.section_reflect hv hf hm.section_mem
    simp only [pointAt, sectionSet, mem_ofPred_eq, liftState_fst, liftState_snd, energy_liftState]
    exact hs
  · apply periodic_lift (j d) (Cut.endpoint_edge r j p.2 d)
    apply periodic_of_return
    have hy := hm.periodic
    change flow p.1.1 ((a ^ offset d r)⁻¹ • Factors.endpoint d (Cut.edge r j p.2)) _ _ = _ at hy
    rw [flow_dilate, inv_mul_eq_div] at hy
    rw [timeAt, flow_reflect hv, hy]

/-- A continued full period is the chosen return of the original native
branch, by uniqueness of its time in the original open window. -/
theorem branch_return (A : Branch (j d 0) (j d 0)) (hk : anchor a r j d h ∈ V)
    (hv : ∀ i, v d i ^ 2 = 1)
    (hs : (Cut.params β E h, read (j d 0) (Cut.markedState a r j y v d h)) ∈ A.source)
    (ht : A.time (Cut.params β E h, read (j d 0) (Cut.markedState a r j y v d h)) =
      Cut.markedTime a r j T d h)
    (hp : 0 < Cut.markedTime a r j T d h)
    (ho : 0 < (Cut.markedState a r j y v d h).2 (j d 0)) :
    ∀ᶠ p in 𝓝 (Cut.params β E h),
      let c := m.coord a r j v d h p
      (p,c) ∈ A.source ∧ 0 < A.time (p,c) ∧ A.map (p,c) = c ∧
      start (p,c) = m.pointAt a r j v d h p ∧ A.time (p,c) = m.timeAt a r j d h p := by
  obtain ⟨he,he'⟩ := (m.agree_end v hk).self_of_nhds
  obtain ⟨hc,hD⟩ := m.smooth_end v hk
  have hu : (Cut.params β E h,m.coord a r j v d h (Cut.params β E h)) ∈ A.source := by
    rw [coord, Cut.params, he]
    exact hs
  have hw : m.timeAt a r j d h ((β,E),h) ∈ A.window := by
    rw [he', ← ht]
    exact A.time_mem _ hs
  have H : ContinuousAt (fun p => (p,m.coord a r j v d h p)) ((β,E),h) :=
    continuousAt_id.prodMk hc.continuousAt
  have hret := ((smooth_normalized a r j d).continuous.tendsto ((β,E),h)).eventually
    (m.local_return _ hk)
  filter_upwards [hret, H.eventually (A.isOpen_source.mem_nhds hu),
    hD.continuousAt.eventually (A.isOpen_window.mem_nhds hw),
    hD.continuousAt.eventually (lt_mem_nhds (show 0 < m.timeAt a r j d h ((β,E),h)
      from he'.symm ▸ hp))] with p hh hsrc hwin hpos
  obtain ⟨hsec,hper⟩ := m.section_period hv (m.orientation hk (hv 0) ho) hh.2.2
  obtain ⟨hz,hT,hf⟩ := Cut.return_in_window A hsec hsrc hwin hper
  exact ⟨hsrc,hpos.trans_eq hT.symm,hf,hz,hT⟩

end MovingMarks
end Kirchhoff.Weights.CutReference
