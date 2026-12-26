module

public import Damping.ChainArc

@[expose] public section

noncomputable section
namespace Damping.Chain

open Kirchhoff Kirchhoff.Modal Matrix
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {a : X} {ι : Type*} [Fintype ι]

theorem continuousAt_rad {q : X → Pair} (hq : ContinuousAt q a) :
    ContinuousAt (fun x => rad (q x)) a :=
  (hq.fst.pow 2).add (hq.snd.pow 2)

theorem continuousAt_perp {q : X → Pair} (hq : ContinuousAt q a) (hn : rad (q a) ≠ 0) :
    ContinuousAt (fun x => perp (q x)) a :=
  (hq.snd.div (continuousAt_rad hq) hn).prodMk (hq.fst.neg.div (continuousAt_rad hq) hn)

theorem continuousAt_coord {q w : X → Pair} (hq : ContinuousAt q a) (hw : ContinuousAt w a)
    (hn : rad (q a) ≠ 0) : ContinuousAt (fun x => coord (q x) (w x)) a :=
  (((hq.fst.mul hw.fst).add (hq.snd.mul hw.snd)).div (continuousAt_rad hq) hn).prodMk
    ((hq.snd.mul hw.fst).sub (hq.fst.mul hw.snd))

omit [Fintype ι] in
theorem continuousAt_entry {z : X → State ι} (hz : ContinuousAt z a) (i : ι) :
    ContinuousAt (fun x => entry (z x) i) a :=
  ((continuous_apply i).continuousAt.comp hz.fst).prodMk
    ((continuous_apply i).continuousAt.comp hz.snd)

theorem continuousAt_changed {q r : X → Pair} {T : X → Operator}
    (hq : ContinuousAt q a) (hr : ContinuousAt r a) (hT : ContinuousAt T a)
    (hn : rad (q a) ≠ 0) (hm : rad (r a) ≠ 0) :
    ContinuousAt (fun x => changed (q x) (r x) (T x)) a := by
  have hf := continuousAt_coord hr (hT.clm_apply hq) hm
  have hs := continuousAt_coord hr (hT.clm_apply (continuousAt_perp hq hn)) hm
  simp only [← changed_first] at hf
  simp only [← changed_second] at hs
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hf.fst
  · exact hs.fst
  · exact hf.snd
  · exact hs.snd

theorem continuousAt_columnSlope {β r t : X → ℝ} {h : X → ι → ℝ}
    {z : X → State ι} {p : X → Pair} (i : ι)
    (hβ : ContinuousAt β a) (hh : ContinuousAt h a) (hz : ContinuousAt z a)
    (hr : ContinuousAt r a) (hp : ContinuousAt p a) (ht : ContinuousAt t a) :
    ContinuousAt (fun x => columnSlope (β x) (h x) (z x) i (r x) (p x) (t x)) a := by
  have hc : Continuous (fun y : (((ℝ × (ι → ℝ)) × State ι) × (ℝ × Pair)) × ℝ =>
      columnSlope y.1.1.1.1 y.1.1.1.2 y.1.1.2 i y.1.2.1 y.1.2.2 y.2) :=
    continuous_columnSlope i continuous_fst.fst.fst.fst continuous_fst.fst.fst.snd
      continuous_fst.fst.snd continuous_fst.snd.fst continuous_fst.snd.snd continuous_snd
  let f := fun x => ((((β x, h x), z x), (r x, p x)), t x)
  have hf : ContinuousAt f a :=
    (((hβ.prodMk hh).prodMk hz).prodMk (hr.prodMk hp)).prodMk ht
  have he := hc.continuousAt.comp' (x := a) (f := f) hf
  dsimp only [f] at he
  exact he

private theorem at_flow {β t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι}
    (hβ : ContinuousAt β a) (hh : ContinuousAt h a) (hz : ContinuousAt z a)
    (ht : ContinuousAt t a) :
    ContinuousAt (fun x => flow (β x) (h x) (z x) (t x)) a := by
  let f := fun x => (((β x, h x), z x), t x)
  have hf : ContinuousAt f a := ((hβ.prodMk hh).prodMk hz).prodMk ht
  have he := (contDiff_flow_joint (ι := ι)).continuous.continuousAt.comp' (f := f) hf
  dsimp only [f] at he
  exact he

private theorem at_operator {β t r : X → ℝ} {h : X → ι → ℝ} {z : X → State ι}
    (hβ : ContinuousAt β a) (hh : ContinuousAt h a) (hz : ContinuousAt z a)
    (hr : ContinuousAt r a) (ht : ContinuousAt t a) :
    ContinuousAt (fun x => passiveTransfer (β x) (h x) (z x) (r x) (t x)) a := by
  let f := fun x => ((((β x, h x), z x), r x), t x)
  have hf : ContinuousAt f a := (((hβ.prodMk hh).prodMk hz).prodMk hr).prodMk ht
  have he := (contDiff_passiveTransfer_joint (ι := ι)).continuous.continuousAt.comp' (f := f) hf
  dsimp only [f] at he
  exact he

theorem continuousAt_arc {β d t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι} (i : ι)
    (hβ : ContinuousAt β a) (hh : ContinuousAt h a) (hz : ContinuousAt z a)
    (hd : ContinuousAt d a) (ht : ContinuousAt t a) (hn : rad (entry (z a) i) ≠ 0) :
    ContinuousAt (fun x => arc (β x) (h x) (z x) i (d x) (t x)) a := by
  have hq := continuousAt_entry hz i
  have hr : ContinuousAt (fun x => (1+d x)*h x i) a :=
    (continuousAt_const.add hd).mul ((continuous_apply i).continuousAt.comp hh)
  have hf := at_flow hβ hh hz ht
  have hT := at_operator hβ hh hz hr ht
  have hm := continuousAt_changed hq (continuousAt_entry hf i) hT hn
    (active_nonzero (β a) (h a) hn (t a))
  have hc := continuousAt_columnSlope i hβ hh hz hr hq ht
  have hv := continuousAt_columnSlope i hβ hh hz hr (continuousAt_perp hq hn) ht
  dsimp only [arc, active]
  exact hm.prodMk (hc.prodMk hv)

end Damping.Chain
