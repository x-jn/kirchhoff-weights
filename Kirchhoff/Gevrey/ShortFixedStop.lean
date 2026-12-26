module

public import Kirchhoff.Cascade.TrialStop
public import Kirchhoff.Gevrey.ShortFixed
public import Kirchhoff.Gevrey.FixedArcsMatches

@[expose] public section

/-!
# Continuity for the fixed-energy arcs

The selected zero of each designated crossing is continuous by the closed
graph argument on its compact window. Both time directions of a transfer
use the same selected root.

Adapted from Jianuo Xu, Cascade/TrialContinuity and TrialStop,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade
open Trial Gluing Set
open Trial.ArcTable (fixedArc fixedInput_continuous)

variable {N : ℕ} {w : ℕ → ℕ}

theorem fixedArc_continuous (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (s : Node N w) :
    Continuous (fun p : Table N w Pair × ℝ => fixedArc β E ω σ p.1 s p.2) :=
  Modal.contDiff_flow_joint.continuous.comp
    (((continuous_const.prodMk continuous_const).prodMk
      ((fixedInput_continuous β E s).comp continuous_fst)).prodMk continuous_snd)

variable {N : ℕ} {w : ℕ → ℕ} {β E l u : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {U : Set (Table N w Pair)} {time : Table N w Pair → Node N w → ℝ}

theorem fixedArc_stop_continuousOn (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (s : Node N w)
    (ht : ContinuousOn (fun x => time x s) U) :
    ContinuousOn (fun x => fixedArc β E ω σ x s (time x s)) U := by
  exact (fixedArc_continuous β E ω σ s).comp_continuousOn'
    (f := fun x => (x, time x s)) (continuousOn_id.prodMk ht)

/-- Retain arbitrary additional estimates at the selected root. They
need not themselves depend continuously on the table. -/
theorem exists_continuous_stops
    {a b : Table N w Pair → Node N w → ℝ}
    (ha : ∀ s t, Step s t → ContinuousOn (fun x => a x s) U)
    (hb : ∀ s t, Step s t → ContinuousOn (fun x => b x s) U)
    (Q : Table N w Pair → Node N w → Node N w → ℝ → Prop)
    (h : ∀ x ∈ U, ∀ s t, Step s t → ∃ r ∈ Icc (a x s) (b x s),
      r ∈ Icc l u ∧ (fixedArc β E ω σ x s r).1 (markMode t) = 0 ∧ Q x s t r ∧
      ∀ y ∈ Icc (a x s) (b x s), (fixedArc β E ω σ x s y).1 (markMode t) = 0 → y = r) :
    ∃ time : Table N w Pair → Node N w → ℝ,
      (∀ s t, Step s t → ContinuousOn (fun x => time x s) U) ∧
      ∀ x ∈ U, ∀ s t, Step s t → time x s ∈ Icc (a x s) (b x s) ∧
        time x s ∈ Icc l u ∧ (fixedArc β E ω σ x s (time x s)).1 (markMode t) = 0 ∧
        Q x s t (time x s) ∧
        ∀ y ∈ Icc (a x s) (b x s), (fixedArc β E ω σ x s y).1 (markMode t) = 0 → y = time x s := by
  have hsel (x) (hx : x ∈ U) (s : Node N w) : ∃ r, ∀ t, Step s t →
      r ∈ Icc (a x s) (b x s) ∧ r ∈ Icc l u ∧ (fixedArc β E ω σ x s r).1 (markMode t) = 0 ∧
      Q x s t r ∧ ∀ y ∈ Icc (a x s) (b x s),
        (fixedArc β E ω σ x s y).1 (markMode t) = 0 → y = r := by
    by_cases he : ∃ t, Step s t
    · obtain ⟨t, ht⟩ := he
      obtain ⟨r, hr⟩ := h x hx s t ht
      refine ⟨r, fun t' ht' => ?_⟩
      obtain rfl := (step_unique ht ht' rfl).2
      exact hr
    · exact ⟨0, fun t ht => (he ⟨t, ht⟩).elim⟩
  choose! time ht using hsel
  refine ⟨time, ?_, ht⟩
  intro s t hst
  exact continuousOn_of_unique_window
    ((continuous_apply (markMode t)).comp (fixedArc_continuous β E ω σ s).fst)
    (ha s t hst) (hb s t hst) (fun x hx => (ht x hx s t hst).2.1)
    (fun x hx => (ht x hx s t hst).1) (fun x hx => (ht x hx s t hst).2.2.1)
    (fun x hx => (ht x hx s t hst).2.2.2.2)

#print axioms fixedArc_stop_continuousOn
#print axioms exists_continuous_stops

end Kirchhoff.Gevrey.ShortFixed
