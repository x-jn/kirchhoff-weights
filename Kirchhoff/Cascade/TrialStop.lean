module

public import Kirchhoff.Cascade.TrialContinuity
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Continuity of selected trial crossings

The local crossing window can move with the input table. Its closed endpoints
and uniqueness of the designated zero make the graph of the stopping time
closed. All durations lie in one compact interval. This argument allows other
crossings outside the designated window.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Gluing Set

/-- In a continuous family with continuous window endpoints, any selection of
the unique zero in the closed window is continuous as long as its values lie
in a fixed compact interval. -/
theorem continuousOn_of_unique_window {X : Type*} [TopologicalSpace X]
    {U : Set X} {f : X × ℝ → ℝ} {a b t : X → ℝ} {l u : ℝ}
    (hf : Continuous f) (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (ht : ∀ x ∈ U, t x ∈ Icc l u)
    (hw : ∀ x ∈ U, t x ∈ Icc (a x) (b x))
    (hz : ∀ x ∈ U, f (x, t x) = 0)
    (huniq : ∀ x ∈ U, ∀ r ∈ Icc (a x) (b x), f (x, r) = 0 → r = t x) :
    ContinuousOn t U := by
  let g : U → Icc l u := fun x => ⟨t x.val, ht _ x.property⟩
  have hg : Continuous g := by
    apply continuous_of_isClosed_graph
    have he : g.graph = {p : U × Icc l u | a p.1.val ≤ p.2.val} ∩
        {p : U × Icc l u | p.2.val ≤ b p.1.val} ∩
        {p : U × Icc l u | f (p.1.val, p.2.val) = 0} := by
      ext ⟨x, r⟩
      change g x = r ↔ (a x.val ≤ r.val ∧ r.val ≤ b x.val) ∧ f (x.val, r.val) = 0
      constructor
      · rintro rfl
        exact ⟨hw _ x.property, hz _ x.property⟩
      · rintro ⟨hr, he⟩
        exact Subtype.ext (huniq _ x.property _ hr he).symm
    rw [he]
    have hc : Continuous (fun p : U × Icc l u => p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp ha).comp continuous_fst)
      hc).inter (isClosed_le hc
      ((continuousOn_iff_continuous_domRestrict.mp hb).comp continuous_fst))).inter
      (isClosed_eq (hf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk hc))
        continuous_const)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hg)

variable {N : ℕ} {w : ℕ → ℕ} {β E l u : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
  {U : Set (Table N w Pair)} {time : Table N w Pair → Node N w → ℝ}

theorem localArc_continuous (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (s : Node N w) :
    Continuous (fun p : Table N w Pair × ℝ => localArc β E ω σ p.1 s p.2) := by
  have hB : Continuous (fun p : Table N w Pair × ℝ =>
      β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) p.1) :=
    continuous_const.sub ((Data.terminal_continuous _).comp continuous_fst)
  exact Modal.contDiff_flow_joint.continuous.comp
    (((hB.prodMk continuous_const).prodMk ((inputState_continuous β E s).comp continuous_fst)).prodMk
      continuous_snd)

theorem localArc_stop_continuousOn (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (s : Node N w)
    (ht : ContinuousOn (fun x => time x s) U) :
    ContinuousOn (fun x => localArc β E ω σ x s (time x s)) U := by
  exact (localArc_continuous β E ω σ s).comp_continuousOn'
    (f := fun x => (x, time x s)) (continuousOn_id.prodMk ht)

/-- Retain arbitrary additional estimates at the selected root. They
need not themselves depend continuously on the table. -/
theorem exists_continuous_stops
    {a b : Table N w Pair → Node N w → ℝ}
    (ha : ∀ s t, Step s t → ContinuousOn (fun x => a x s) U)
    (hb : ∀ s t, Step s t → ContinuousOn (fun x => b x s) U)
    (Q : Table N w Pair → Node N w → Node N w → ℝ → Prop)
    (h : ∀ x ∈ U, ∀ s t, Step s t → ∃ r ∈ Icc (a x s) (b x s),
      r ∈ Icc l u ∧ (localArc β E ω σ x s r).1 (markMode t) = 0 ∧ Q x s t r ∧
      ∀ y ∈ Icc (a x s) (b x s), (localArc β E ω σ x s y).1 (markMode t) = 0 → y = r) :
    ∃ time : Table N w Pair → Node N w → ℝ,
      (∀ s t, Step s t → ContinuousOn (fun x => time x s) U) ∧
      ∀ x ∈ U, ∀ s t, Step s t → time x s ∈ Icc (a x s) (b x s) ∧
        time x s ∈ Icc l u ∧ (localArc β E ω σ x s (time x s)).1 (markMode t) = 0 ∧
        Q x s t (time x s) ∧
        ∀ y ∈ Icc (a x s) (b x s), (localArc β E ω σ x s y).1 (markMode t) = 0 → y = time x s := by
  have hsel (x) (hx : x ∈ U) (s : Node N w) : ∃ r, ∀ t, Step s t →
      r ∈ Icc (a x s) (b x s) ∧ r ∈ Icc l u ∧ (localArc β E ω σ x s r).1 (markMode t) = 0 ∧
      Q x s t r ∧ ∀ y ∈ Icc (a x s) (b x s),
        (localArc β E ω σ x s y).1 (markMode t) = 0 → y = r := by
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
    ((continuous_apply (markMode t)).comp (localArc_continuous β E ω σ s).fst)
    (ha s t hst) (hb s t hst) (fun x hx => (ht x hx s t hst).2.1)
    (fun x hx => (ht x hx s t hst).1) (fun x hx => (ht x hx s t hst).2.2.1)
    (fun x hx => (ht x hx s t hst).2.2.2.2)

end Kirchhoff.Cascade.Trial
