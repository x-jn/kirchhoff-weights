module

public import Weights.FactorsMean
public import Weights.CutMovingMarks

@[expose] public section

/-!
# Consistency of the moving chart at the long mark

Two continuations based at the same marked state agree on a full
neighborhood in the physical parameters and both active frequencies.
This gives a single smaller box where the old-mode reference and
every native edge use the same two-mode period.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Modal Modal.Mark Cascade Cascade.MarkTemplates Set Metric Filter Topology
open Homogeneous
open CutReference (MovingMarks)

theorem moving_germ {β E : ℝ} {B : Fin 4 → Return} {V : Set Key}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {k : Key}
    (m : MovingMarks β E B V y T) (F : (B k.1).Family)
    (hk : k ∈ V) (hb : ((β,E),k.2) ∈ F.base)
    (hs : state F ((β,E),k.2) = y k) :
    ∀ᶠ p in 𝓝 ((β,E),k.2),
      m.state k p = state F p ∧ m.period k p = period F p := by
  let q : Data₂ := ((β,E),k.2)
  have hm : m.state k q = y k := (m.agree k hk).self_of_nhds.1
  have hp : read 0 (m.state k q) ∈ F.patch := by
    rw [hm,← hs,state,start,read_lift]
    exact F.point_mem _ hb
  have hc := (m.local_return k hk).self_of_nhds.1.continuousAt
  have hr := (contDiff_read (0 : Fin 2) 1).continuous.continuousAt.comp hc
  filter_upwards [m.local_return k hk,F.open_base.mem_nhds hb,
    hr.preimage_mem_nhds (F.open_patch.mem_nhds hp)] with p h hbase hpatch
  have he : F.point p = read 0 (m.state k p) := (F.unique _ hbase _ hpatch).mp h.2.2.fixed
  rw [state,period,he]
  exact ⟨(lift_read h.2.2.section_mem).symm,h.2.2.time.symm⟩

open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
    {Q : Set Physical} {X : Set ℝ} {F : (M.B 0).Family}

def Matches (M : Marks w ε D.endpoints) (F : (M.B 0).Family)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T)
    (Q : Set Physical) (X : Set ℝ) : Prop :=
  ∀ q ∈ Q, ∀ v ∈ X, ∀ d ∈ X,
    let p := dilate (longData q v) d
    m.state (0,Pattern.freq ε 0) p = state F p ∧
      m.period (0,Pattern.freq ε 0) p = period F p

theorem LongFamily.germ (H : LongFamily M F Q X)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T) :
    ∀ᶠ p in 𝓝 (Nearby.settings (Pattern.freq ε 0)),
      m.state (0,Pattern.freq ε 0) p = state F p ∧
      m.period (0,Pattern.freq ε 0) p = period F p := by
  have h1 := mem_of_mem_nhds H.factors
  have hb := (H.scale anchor (mem_of_mem_nhds H.physical) 1 h1 1 h1).1
  obtain ⟨hk,hs,_⟩ := H.original 1 h1 1 h1
  rw [longData,first_rate ε] at hb
  rw [first_rate ε,one_smul] at hk hs
  exact moving_germ (k := (0,Pattern.freq ε 0)) m F hk hb hs

theorem LongFamily.match_box (H : LongFamily M F Q X)
    (m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T) :
    ∃ r : ℝ, 0 < r ∧ closedBall anchor r ⊆ Q ∧ closedBall 1 r ⊆ X ∧
      LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
      Matches M F m (closedBall anchor r) (closedBall 1 r) := by
  let t : Physical × ℝ × ℝ := (anchor,1,1)
  let p := fun s : Physical × ℝ × ℝ => dilate (longData s.1 s.2.1) s.2.2
  have hc : Continuous p :=
    continuous_dilate.comp ((continuous_longData.comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  have hp : p t = Nearby.settings (Pattern.freq ε 0) := by
    simp only [p,t,dilate_one,longData,first_rate ε]
    rfl
  have htp := hc.tendsto t
  rw [hp] at htp
  have hq : ∀ᶠ s : Physical × ℝ × ℝ in 𝓝 t, s.1 ∈ Q :=
    continuousAt_fst.preimage_mem_nhds H.physical
  have hx : ∀ᶠ s : Physical × ℝ × ℝ in 𝓝 t, s.2.1 ∈ X :=
    continuousAt_snd.fst.preimage_mem_nhds H.factors
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (hq.and (hx.and (htp.eventually (H.germ m))))
  have hin (q : Physical) (hq : q ∈ closedBall anchor r)
      (v d : ℝ) (hv : v ∈ closedBall 1 r) (hd : d ∈ closedBall 1 r) :
      (q,v,d) ∈ closedBall t r := by
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact max_le hq (max_le hv hd)
  have h1 := mem_closedBall_self (x := (1:ℝ)) hr.le
  have hQ : closedBall anchor r ⊆ Q :=
    fun q hq => (h (hin q hq 1 1 h1 h1)).1
  have hX : closedBall (1:ℝ) r ⊆ X :=
    fun v hv => (h (hin _ (mem_closedBall_self hr.le) v 1 hv h1)).2.1
  refine ⟨r,hr,hQ,hX,?_,fun q hq v hv d hd => (h (hin q hq v d hv hd)).2.2⟩
  exact ⟨closedBall_mem_nhds _ hr,closedBall_mem_nhds _ hr,
    isCompact_closedBall ..,isCompact_closedBall ..,fun q hq => H.positive q (hQ hq),
    fun d hd => H.pos d (hX hd),fun v hv d hd => H.original v (hX hv) d (hX hd),
    fun q hq v hv d hd => H.scale q (hQ hq) v (hX hv) d (hX hd)⟩

end Kirchhoff.Weights.Coupled
