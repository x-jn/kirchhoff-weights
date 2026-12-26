module

public import Weights.OldCutPeriod
public import Weights.FactorsReference

@[expose] public section

/-!
# Uniform bounds at either marked end

These are joint bounds on the physical parameter and frequency
neighborhood, before any waits or actual labels are fixed.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Filter Set Metric Gevrey.Averaging
open scoped ContDiff

theorem Period.Valid.enlarge {p : Period} {C M : ℝ}
    (h : Valid C p) (hc : 0 < C) (hm : C ≤ M) : Valid M p := by
  have hu {b : ℝ} (h : Admissible C b) : Admissible M b :=
    ⟨(inv_anti₀ hc hm).trans h.1, h.2.trans hm⟩
  exact ⟨hu h.1,h.2.1,fun u ht => hu (h.2.2 u ht)⟩

structure UniformPeriod {Z : Type*} [PseudoMetricSpace Z] (f : Z → Period) (S : Set Z)
    (C : ℝ) : Prop where
  valid : ∀ x ∈ S, Period.Valid C (f x)
  smooth : ∀ x ∈ S, ∀ y ∈ S, Period.Close (f x) (f y) (C * dist x y)

theorem uniform_period {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Period} {S : Set Z} (hS : IsCompact S)
    (h : ∀ u : Z × ℝ, u.1 ∈ S → ContDiffAt ℝ 1 (periodPair f) u)
    (hp : ∀ x ∈ S, 0 < (f x).duration ∧ ∀ u, 0 < (f x).curve u) :
    ∀ᶠ C : ℝ in atTop, UniformPeriod f S C := by
  have hd : ContinuousOn (fun x => (f x).duration) S := by
    intro x hx
    have hc := (h (x,0) hx).continuousAt.fst.comp (f := fun z : Z => (z,(0:ℝ)))
      (continuousAt_id.prodMk continuousAt_const)
    exact hc.continuousWithinAt
  have hh : ContinuousOn (fun q : Z × ℝ => (f q.1).curve q.2) (S ×ˢ Icc (0:ℝ) 1) :=
    fun q hq => (h q hq.1).continuousAt.snd.continuousWithinAt
  have ht := Coupled.compact_admissible hS hd (fun x hx => (hp x hx).1)
  have hb := Coupled.compact_admissible (hS.prod isCompact_Icc) hh
    (fun q hq => (hp _ hq.1).2 q.2)
  filter_upwards [ht,hb,compact_periods hS h] with C ht' hb' hC
  refine ⟨fun x hx => ⟨ht' x hx, ?_, fun u hu => hb' (x,u) ⟨hx,hu⟩⟩, hC⟩
  refine continuous_iff_continuousAt.mpr fun u => ?_
  exact (h (x,u) hx).continuousAt.snd.comp (continuousAt_const.prodMk continuousAt_id)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
variable {S : Set (Cut.Base ι)} {l : Cut.Base ι → Coords r} {b : Cut r k} {j : Fin 3}

theorem positive_cut {w : Params r} (hw : w ∈ b.source j) (hp : 0 < w.1.1.1) :
    0 < (cutPeriod b j w).duration ∧ ∀ t, 0 < (cutPeriod b j w).curve t := by
  fin_cases j
  · exact ⟨hw.2,fun t => Hill.profile_positive hp w.1.2 (start w) (b.time 0 w * t)⟩
  · exact ⟨hw.2,fun t => Hill.profile_positive hp w.1.2 (start w) (b.time 1 w * t)⟩
  · exact ⟨hw.2,fun t => Hill.profile_positive hp w.1.2 (start (b.target w)) (b.time 2 w * t)⟩

theorem uniform_mark (hS : IsCompact S) (hβ : ∀ p ∈ S, 0 < p.1.1)
    (hl : ∀ p ∈ S, ContDiffAt ℝ 2 l p) (hf : ∀ p ∈ S, b.Fixed j p (l p)) :
    ∀ᶠ C : ℝ in atTop, UniformPeriod (fun p => cutPeriod b j (p,l p)) S C := by
  refine uniform_period hS ?_ (fun p hp => positive_cut (hf p hp).mem (hβ p hp))
  intro w hw
  have hg : ContDiffAt ℝ 1 (fun q : Cut.Base ι × ℝ => ((q.1,l q.1),q.2)) w :=
    (contDiffAt_fst.prodMk (((hl _ hw).of_le (by decide)).comp w contDiffAt_fst)).prodMk
      contDiffAt_snd
  have h := (smooth_cut (u := ((w.1,l w.1),w.2)) (hf _ hw).mem).comp w hg
  exact h

end Kirchhoff.Weights.Old
