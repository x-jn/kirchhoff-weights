module

public import Kirchhoff.Gevrey.Orbit
public import Kirchhoff.Cascade.CutResidual

@[expose] public section

/-!
# Exact endpoint identification in the physical chart

Each retained output of the nominal return is the corresponding active
oscillator at the nominal stopping time. The output chart may change at
the central flight. The slot labels also agree between different finite
truncations when their edge and chart agree.

Adapted from Jianuo Xu, `Cascade/CutResidual` and `Cascade/SlotLabels`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.IdealSlot

open Cascade Cascade.Trial Cascade.EdgeTypes Cascade.Trial.ProfileFlight
open Cascade.Gluing (Pair slot)
open Cascade.ActiveSlots (extract)
open Cascade.ReturnResidual (Parameters reorder)
open Modal Modal.Mark

variable {N N' n K : ℕ} {w w' : ℕ → ℕ} {ξ : Type*} {B : Box}
  {s t : Node N w} {s' t' : Node N' w'}

/-- The underlying label is independent of the truncation and of the
lengths of the two half-stays. -/
theorem mode_label {k : EdgeTypes.K n ξ} (s : Node N w) (s' : Node N' w')
    (hs : Fintype.card (S k) = slotCount (edge s))
    (hs' : Fintype.card (S k) = slotCount (edge s'))
    (he : edge s = edge s') (hc : chart s = chart s') (j : S k) :
    (profileSlot s (I k) hs j).val = (profileSlot s' (I k) hs' j).val := by
  by_cases hj : j = I k
  · subst j
    simp [internal, hc]
  rw [profileSlot_switchedLabel _ _ hj, profileSlot_switchedLabel _ _ hj]
  simp [switchedLabel, gen, hc, he]

/-- The target coordinates are read with the same abstract slot index as
the source, even when the central flight switches the omitted oscillator. -/
abbrev target (p : Pattern B K) (h : Step s t) (j : S (kind p.p p.tag s.1)) : Mode N :=
  profileSlot t (I (kind p.p p.tag s.1))
    ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1)) j

theorem target_mem (p : Pattern B K) (h : Step s t) (j : S (kind p.p p.tag s.1)) :
    target p h j ∈ activeModes s ∧ target p h j ≠ markMode t :=
  (h.profile_covers _ _ _).mp ⟨j, rfl⟩

abbrev targetActive (p : Pattern B K) (h : Step s t) (j : S (kind p.p p.tag s.1)) :
    ↥(activeModes s) :=
  ⟨target p h j, (target_mem p h j).1⟩

theorem target_ne_omitted (p : Pattern B K) (h : Step s t) (j : S (kind p.p p.tag s.1)) :
    (target p h j).val ≠ omitted t :=
  profileSlot_ne_omitted _ _ _

section Branch

variable {k : EdgeTypes.K n ξ} {y : Table N w Pair} {D : Data N w Pair}
  {a : Parameters (EdgeTypes.Axis k)} {η : ↥(activeModes s) → ℝ}

/-- Reorder the ideal trajectory once and evaluate the retained coordinate
in the destination chart. This requires no smallness or guard estimates. -/
private theorem branch_eq
    (hy : y ∈ D.box) (h : Step s t) (hk : phase k = Fin.ofNat 4 (edge s))
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t))
    (d d' : Bool) (hds : chart s = edge s + d.toNat) (hdt : chart t = edge t + d'.toNat)
    (cs : Fintype.card {i : EdgeTypes.Axis k // i ≠ pair k d 0} = slotCount (edge s))
    (ct : Fintype.card {i : EdgeTypes.Axis k // i ≠ pair k d' 0} = slotCount (edge t))
    (hη : ∀ i, a.2 i = η (profileEquiv s (pair k d 0) (inside k d) cs i))
    (b : Branch (pair k d 0) (pair k d' 0)) (j : S k)
    (i : ↥(activeModes s)) (hi : i.val = profileSlot t (I k) ht j) :
    let q := extract (profileSlot s (I k) hs) (y s)
    transform (axes k d) (axes k d') b a q j =
      slot (TrialArc.ideal a.1.1 a.1.2 y s η (b.time (a, coordinates (axes k d) q))) i := by
  intro q
  let e := profileEquiv s (pair k d 0) (inside k d) cs
  have hη' : η = a.2 ∘ e.symm := by
    funext u
    rw [Function.comp_apply, hη]
    exact congrArg η (e.apply_symm_apply u).symm
  have hid : e (axes k d' j).val = i := by
    apply Subtype.ext
    exact (profile_equiv_same s t hk h.1 d d' hds hdt cs ct _).trans
      ((profile_equiv_kept t d' ht ct j).trans hi.symm)
  let z := (a, coordinates (axes k d) q)
  change slot (arc z (b.time z)) (axes k d' j).val =
    slot (TrialArc.ideal a.1.1 a.1.2 y s η (b.time z)) i
  have hc : reorder e (TrialArc.ideal a.1.1 a.1.2 y s η (b.time z)) = arc z (b.time z) := by
    rw [hη']
    exact (realizes_axis hy d hs cs).ideal_eq a (b.time z)
  rw [← hc, ← hid]
  rfl

/-- The left and right returns and the central flight use the same
destination slot convention, with the frame permutation on the right. -/
private theorem cut_eq
    (hy : y ∈ D.box) (h : Step s t) (hk : phase k = Fin.ofNat 4 (edge s))
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t))
    (hη : ∀ d : Bool, chart s = edge s + d.toNat →
      ∀ (cs : Fintype.card {u : EdgeTypes.Axis k // u ≠ pair k d 0} = slotCount (edge s)) u,
        a.2 u = η (profileEquiv s (pair k d 0) (inside k d) cs u))
    (c : Cut (r k) (EdgeTypes.t k)) (hframe : c.frame = CutFrame.frame (phase k))
    (j : S k) (i : ↥(activeModes s)) (hi : i.val = profileSlot t (I k) ht j) :
    let q := extract (profileSlot s (I k) hs) (y s)
    c.F a (Wiring.time s).val q j =
      slot (TrialArc.ideal a.1.1 a.1.2 y s η (c.time (Cut.tag (Wiring.time s).val) (a,q))) i := by
  intro q
  have cs (d : Bool) : Fintype.card {u : EdgeTypes.Axis k // u ≠ pair k d 0} = slotCount (edge s) :=
    (card_side k d).trans ((card_S k).symm.trans hs)
  have ct (d : Bool) : Fintype.card {u : EdgeTypes.Axis k // u ≠ pair k d 0} = slotCount (edge t) :=
    (cs d).trans (congrArg slotCount h.1)
  have hcoord : c.frame = (coordinates (axes k true)).symm.toContinuousLinearEquiv := by
    rw [hframe]
    ext z l <;> rfl
  rcases lt_trichotomy (Wiring.time s).val 0 with hn | hn | hn
  · have hds : chart s = edge s + false.toNat := by
      rw [Wiring.chart_time, ite_eq_left hn.le]; rfl
    have hdt : chart t = edge t + false.toNat := by
      rw [Wiring.chart_time, Wiring.step_time h, ite_eq_left (by omega)]; rfl
    rw [Cut.F_left c a hn, Cut.tag_left hn]
    exact branch_eq (a := a) hy h hk hs ht false false hds hdt (cs false) (ct false)
      (hη _ hds _) c.left j i hi
  · have hds : chart s = edge s + false.toNat := by
      rw [Wiring.chart_time, ite_eq_left hn.le]; rfl
    have hdt : chart t = edge t + true.toNat := by
      rw [Wiring.chart_time, Wiring.step_time h, ite_eq_right (by omega)]; rfl
    rw [hn, Cut.F_central c a _ hcoord]
    exact branch_eq (a := a) hy h hk hs ht false true hds hdt (cs false) (ct true)
      (hη _ hds _) c.fly j i hi
  · have hds : chart s = edge s + true.toNat := by
      rw [Wiring.chart_time, ite_eq_right hn.not_ge]; rfl
    have hdt : chart t = edge t + true.toNat := by
      rw [Wiring.chart_time, Wiring.step_time h, ite_eq_right (by omega)]; rfl
    rw [Cut.F_right c a _ hcoord hn, Cut.tag_right hn]
    simp only [Cut.time, Function.comp_apply, Cut.target, hcoord]
    exact branch_eq (a := a) hy h hk hs ht true true hds hdt (cs true) (ct true)
      (hη _ hds _) c.right j i hi

end Branch

variable {p : Pattern B K}

/-- Exact return identity at the nominal time of a trial table. -/
theorem table_eq (p : Pattern B K) {D : Data N w Pair} {x : Table N w Pair}
    (hx : x ∈ D.box) (h : Step s t) (j : S (kind p.p p.tag s.1)) :
    p.familyMap (kind p.p p.tag s.1) (Wiring.time s).val
      (Active.input I (kind_card p.p p.tag) x s) j =
      slot (TrialArc.ideal B.β B.E x s (Far.idealRates p.freq B.a s)
        (p.nominal x s)) (targetActive p h j) := by
  let k := kind p.p p.tag s.1
  exact cut_eq (k := k) (a := cutParams B.β B.E B.a B.f B.g p.b k)
    hx h (phase_index p.p p.tag s.1.val) (kind_card p.p p.tag s.1)
    ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
    (profile_rates B.ha₀ B.f B.g p.b p.tag s) (p.cuts k) (p.family.frame k)
    j (targetActive p h j) rfl

/-- The nominal map used in the variational equation agrees, slot by slot,
with the active flow in the physical source ordering. -/
theorem map_eq (o : Orbit p) {s t : Node o.N o.w} (h : Step s t)
    (j : S (kind p.p p.tag s.1)) :
    p.familyMap (kind p.p p.tag s.1) (Wiring.time s).val
      (Active.input I (kind_card p.p p.tag) o.x s) j =
      slot (TrialArc.ideal B.β B.E o.x s (Far.idealRates p.freq B.a s)
        (p.nominal o.x s)) (targetActive p h j) :=
  table_eq p o.mem h j

theorem target_internal (p : Pattern B K) (h : Step s t) :
    (target p h (I (kind p.p p.tag s.1))).val = internal t :=
  profileSlot_internal _ _

/-- A fixed-slot version that can be used for two different truncations
without transporting the abstract index through an equality. -/
abbrev output (h : Step s t) {k : EdgeTypes.K n ξ}
    (ht : Fintype.card (S k) = slotCount (edge t)) (j : S k) : ↥(activeModes s) :=
  ⟨profileSlot t (I k) ht j, ((h.profile_covers (I k) ht _).mp ⟨j,rfl⟩).1⟩

theorem output_ne_mark (h : Step s t) {k : EdgeTypes.K n ξ}
    (ht : Fintype.card (S k) = slotCount (edge t)) (j : S k) :
    (output h ht j).val ≠ markMode t :=
  ((h.profile_covers (I k) ht _).mp ⟨j,rfl⟩).2

theorem map_eq_of_kind (o : Orbit p) {s t : Node o.N o.w} (h : Step s t)
    {k : EdgeTypes.K p.p Bool} (hk : k = kind p.p p.tag s.1)
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge t)) (j : S k) :
    p.familyMap k (Wiring.time s).val (extract (profileSlot s (I k) hs) (o.x s)) j =
      slot (TrialArc.ideal B.β B.E o.x s (Far.idealRates p.freq B.a s)
        (p.nominal o.x s)) (output h ht j) := by
  subst k
  exact map_eq o h j

/-- Pair the retained source and target slots at a common abstract index.
At a change of chart the two endpoint labels need not coincide with each other. -/
theorem pair_labels {k : EdgeTypes.K n ξ} (h : Step s t) (h' : Step s' t')
    (hs : Fintype.card (S k) = slotCount (edge s))
    (hs' : Fintype.card (S k) = slotCount (edge s'))
    (ht : Fintype.card (S k) = slotCount (edge t))
    (ht' : Fintype.card (S k) = slotCount (edge t'))
    (he : edge s = edge s') (hc : chart s = chart s') (hc' : chart t = chart t') (j : S k) :
    (profileSlot s (I k) hs j).val = (profileSlot s' (I k) hs' j).val ∧
    (profileSlot s (I k) hs j).val ≠ omitted s ∧
    (profileSlot s' (I k) hs' j).val ≠ omitted s' ∧
    (output h ht j).val.val = (output h' ht' j).val.val ∧
    (output h ht j).val.val ≠ omitted t ∧
    (output h' ht' j).val.val ≠ omitted t' :=
  ⟨mode_label s s' hs hs' he hc j, profileSlot_ne_omitted _ _ _,
    profileSlot_ne_omitted _ _ _,
    mode_label t t' ht ht' (h.1.symm.trans (he.trans h'.1)) hc' j,
    profileSlot_ne_omitted _ _ _, profileSlot_ne_omitted _ _ _⟩

end Kirchhoff.Gevrey.IdealSlot
