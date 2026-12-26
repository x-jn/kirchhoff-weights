module

public import Weights.CutOrbit
public import Weights.CutJointBox

@[expose] public section

/-!
# Periods and the limits of reference flight times

At the original scalar parameters, each moving endpoint is the
prescribed mark with the given sign and clock. On the whole box the
physical periods are smooth and belong to the same compact interval
as the individual flight times.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology ContDiff

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

private theorem smooth_lift {ι : Type} [Fintype ι] (j : Fin 2 ↪ ι) :
    ContDiff ℝ ∞ (liftState j) := by
  change ContDiff ℝ ∞ (fun x : Pair => ((liftState j x).1,(liftState j x).2))
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hi
      simp only [liftState_fst]
      exact contDiff_pi.mp contDiff_fst k
    · simp only [fun x => liftState_fst_zero j x hi]
      exact contDiff_const
  · apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hi
      simp only [liftState_snd]
      exact contDiff_pi.mp contDiff_snd k
    · simp only [fun x => liftState_snd_zero j x hi]
      exact contDiff_const

theorem JointRoom.original_end (H : JointRoom X δ D) (r : Fin 4) (d : Bool)
    {z : Profile.Quad} (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    let h := nominalRates a f g r
    let u := rates a f g r z
    m.pointAt a r (pair r) (P r).v d h ((β,E),u) = Cut.markedState a r (pair r) y (P r).v d u ∧
    m.timeAt a r (pair r) d h ((β,E),u) = Cut.markedTime a r (pair r) T d u := by
  intro h u
  obtain ⟨hs,ht⟩ := (H.marks _ (mem_closedBall_self H.positive.le) _ hz r d).2.2.2
  rw [MovingMarks.pointAt,MovingMarks.timeAt]
  change m.state (anchor a r (pair r) d h) (normalized a r (pair r) d ((β,E),u)) =
    y (anchor a r (pair r) d u) at hs
  change m.period (anchor a r (pair r) d h) (normalized a r (pair r) d ((β,E),u)) =
    T (anchor a r (pair r) d u) at ht
  rw [hs,ht]
  exact ⟨rfl,rfl⟩

theorem JointRoom.smooth_end (H : JointRoom X δ D) (r : Fin 4) (d : Bool)
    {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    let j := input a f g r
    let h := nominalRates a f g r
    let Y := m.pointAt a r (pair r) (P r).v d h ∘ j
    ContDiffAt ℝ ∞ Y (q,z) ∧
    ContDiffAt ℝ ∞ (m.timeAt a r (pair r) d h ∘ j) (q,z) ∧
    ∀ t : ℝ, ContDiffAt ℝ ∞ (fun u : Parameters × ℝ =>
      flow u.1.1.1 (j u.1).2 (Y u.1) u.2) ((q,z),t) := by
  intro j h Y
  have hj := (input_smooth a f g r).contDiffAt (x := (q,z))
  have hn := ((smooth_normalized a r (pair r) d).comp (input_smooth a f g r)).contDiffAt
    (x := (q,z))
  obtain ⟨hs,ht,_⟩ := H.marks q hq z hz r d
  have hy : ContDiffAt ℝ ∞ Y (q,z) :=
    (smooth_lift (pair r d)).contDiffAt.comp _
      ((Nearby.SignedPhase.contDiff_reflect ((P r).v d)).contDiffAt.comp _
        (hs.comp (q,z) hn))
  refine ⟨hy,(ht.comp (q,z) hn).div_const (a ^ offset d r),?_⟩
  intro t
  have hc : ContDiffAt ℝ ∞ (fun u : Parameters × ℝ =>
      (((u.1.1.1,(j u.1).2),Y u.1),u.2)) ((q,z),t) :=
    ((contDiffAt_fst.fst.fst.prodMk (hj.snd.comp (f := Prod.fst) ((q,z),t) contDiffAt_fst)).prodMk
      (hy.comp (f := Prod.fst) ((q,z),t) contDiffAt_fst)).prodMk contDiffAt_snd
  exact contDiff_flow_joint.contDiffAt.comp _ hc

theorem Room.period_limits (H : Room X δ D) (r : Fin 4)
    {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ) :
    let p := input a f g r (q,z)
    let t := fun i => (P r).b.time (Cut.tag i) (p,(X r).x p i)
    let τ := fun d => m.timeAt a r (pair r) d (nominalRates a f g r) p
    Tendsto t atBot (𝓝 (τ false)) ∧ Tendsto t atTop (𝓝 (τ true)) ∧
      ∀ d, τ d ∈ Set.Icc δ D := by
  intro p t τ
  have hc := Inverse.nominal_of_continued (H.continued r hq hz) (X r).rate
  have hp := closedBall_subset_closedBall (half_le_self (X r).radius.le) (H.inside r _ hq _ hz)
  obtain ⟨_,_,hL,hR⟩ := (X r).identified p hp
  have hl : Tendsto t atBot (𝓝 (τ false)) := by
    unfold τ
    rw [← hL]
    have hu := ((P r).b.smooth_time (j := 0) hc.first.mem.1).continuousAt.tendsto
    refine (hu.comp (tendsto_const_nhds.prodMk_nhds hc.past)).congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    simp only [t,p, Cut.tag_left hi, Function.comp_apply]
  have hr : Tendsto t atTop (𝓝 (τ true)) := by
    unfold τ
    rw [← hR]
    have hu := ((P r).b.smooth_time (j := 2) hc.last.mem.1).continuousAt.tendsto
    refine (hu.comp (tendsto_const_nhds.prodMk_nhds hc.future)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    simp only [t,p, Cut.tag_right hi, Function.comp_apply]
  refine ⟨hl,hr,?_⟩
  intro d
  cases d
  · exact isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall (H.duration r hq hz))
  · exact isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall (H.duration r hq hz))

end Kirchhoff.Weights.CutReference
