module

public import Kirchhoff.Gevrey.OrbitTaylorData
public import Kirchhoff.Gevrey.IdealSlot
public import Kirchhoff.Gevrey.ActiveInverseAligned
public import Kirchhoff.Gevrey.AlignedWalk

@[expose] public section

/-!
# The paired row on a shortened common prefix

The active input of each physical step is read at the embedded source.
The target in the Taylor estimate is the actual next row, before any
extra returns inserted on either side. The artificial terminal source
can likewise be compared to a further actual step on each side.
-/

noncomputable section
namespace Kirchhoff.Gevrey.OrbitTaylor

open Cascade Cascade.Trial Cascade.EdgeTypes Aligned
open Cascade.ActiveSlots (extract)
open ActiveInverse (pull physical)

variable {B : Box} {K J m W L n : ℕ} {w : ℕ → ℕ} {p : Pattern B K}
  {o o' : Orbit p} {C δ D : ℝ}
  (P : Plan m W L o.N w o.w) (Q : Plan m W L o'.N w o'.w)

/-- The slot reading agrees exactly with the physical pullback used
in the finite comparison inverse. -/
theorem read_pull (s : Node L w) (k : EdgeTypes.K p.p Bool)
    (hs : Fintype.card (S k) = slotCount (edge s)) :
    extract (profileSlot s (I k) hs) (pull P o.x s) = read o (P.embed s) k hs := by
  funext j
  have he : P.embedMode (profileSlot s (I k) hs j) = profileSlot (P.embed s) (I k) hs j :=
    Subtype.ext (IdealSlot.mode_label s (P.embed s) hs hs rfl (P.chart_embed s).symm j)
  exact congrArg (o.x (P.embed s)) he

theorem physical_pull_diff (e : Wiring.Edge L) (i : Wiring.Times w e) :
    physical I (kind_card p.p p.tag) (pull P o.x - pull Q o'.x) e i =
      read o (P.embed (Wiring.node w e i)) (kind p.p p.tag e) (kind_card p.p p.tag e) -
      read o' (Q.embed (Wiring.node w e i)) (kind p.p p.tag e) (kind_card p.p p.tag e) := by
  let s := Wiring.node w e i
  change extract (profileSlot s (I (kind p.p p.tag e)) (kind_card p.p p.tag e))
    (pull P o.x s - pull Q o'.x s) = _
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (read_pull (o := o) P s (kind p.p p.tag e) (kind_card p.p p.tag e))
    (read_pull (o := o') Q s (kind p.p p.tag e) (kind_card p.p p.tag e))

/-- No active label is lost in the shortened table. The bound for the
omitted slot follows from both trial boxes. -/
theorem activeDiff_iff (hD : 0 ≤ D) :
    (∀ s : Node L w, ArcStability.ActiveDiff o o' (P.embed s) (Q.embed s) D) ↔
    ‖physical I (kind_card p.p p.tag) (pull P o.x - pull Q o'.x)‖ ≤ D := by
  rw [ActiveInverse.physical_norm I (kind_card p.p p.tag) hD]
  constructor
  · intro h s i hi _
    exact h s (P.embedMode i) (Q.embedMode i) rfl hi
  intro h s i i' he ha
  by_cases hn : i.val = omitted s
  · rw [o.data.omitted_zero o.mem _ _ (hn.trans (P.omitted_embed s).symm),
      o'.data.omitted_zero o'.mem _ _ (he.symm.trans (hn.trans (Q.omitted_embed s).symm)),
      sub_zero, norm_zero]
    exact hD
  let j : Mode L := Trial.mode i.val (active_retained ha (edge_lt s))
  have hh := h s j ha hn
  change ‖o.x (P.embed s) (P.embedMode j) - o'.x (Q.embed s) (Q.embedMode j)‖ ≤ D at hh
  rw [show P.embedMode j = i from Subtype.ext rfl,
    show Q.embedMode j = i' from Subtype.ext he] at hh
  exact hh

theorem Control.matched (ha : Control p C δ n J)
    (ho : o.J = J) (ho' : o'.J = J) (hR : o.R = o'.R)
    {s t : Node L w} (h : Step s t) (hw : 3 * n ≤ w (chart s))
    (hD : 0 ≤ D) (hx : ArcStability.ActiveDiff o o' (P.embed s) (Q.embed s) D)
    (hp : Duhamel.PassiveDiff o o' (P.embed s) (Q.embed s) D) :
    Result o o' (P.embed s) (P.walk h 0 (Nat.zero_le _))
      (Q.embed s) (Q.walk h 0 (Nat.zero_le _)) (kind p.p p.tag s.1) (Wiring.time s).val
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
      C δ D :=
  ha o o' ho ho' hR _ _ _ _ (P.matched h) (Q.matched h) rfl
    ((P.chart_embed s).trans (Q.chart_embed s).symm)
    ((P.walk_chart h _ _).trans (Q.walk_chart h _ _).symm) _ _ rfl
    (Near.of_embed P s hw) (Near.of_embed Q s hw) _ _ _ _ D hD hx hp

/-- At the artificial endpoint there is no shift in the signed profile
index. The next step lies outside the common truncated array. -/
theorem Near.of_final {N : ℕ} {v : ℕ → ℕ} (P : Plan m W L N w v) {s : Node L w} (hs : Final s) :
    Near n (Wiring.time s).val (Wiring.time (P.embed s)).val := by
  refine Or.inl (P.time_eq_of_depth_eq ?_)
  rw [P.final_depth hs, depth_endpoint (Or.inr hs.2), chart_end hs.2, hs.1]

theorem Control.final (ha : Control p C δ n J)
    (ho : o.J = J) (ho' : o'.J = J) (hR : o.R = o'.R)
    {s : Node L w} (hs : Final s) {t : Node o.N o.w} {t' : Node o'.N o'.w}
    (h : Step (P.embed s) t) (h' : Step (Q.embed s) t') (ht : chart t = chart t')
    (hD : 0 ≤ D) (hx : ArcStability.ActiveDiff o o' (P.embed s) (Q.embed s) D)
    (hp : Duhamel.PassiveDiff o o' (P.embed s) (Q.embed s) D) :
    Result o o' (P.embed s) t (Q.embed s) t' (kind p.p p.tag s.1) (Wiring.time s).val
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h.1))
      (kind_card p.p p.tag s.1) ((kind_card p.p p.tag s.1).trans (congrArg slotCount h'.1))
      C δ D :=
  ha o o' ho ho' hR _ _ _ _ h h' rfl
    ((P.chart_embed s).trans (Q.chart_embed s).symm) ht _ _ rfl
    (Near.of_final P hs) (Near.of_final Q hs) _ _ _ _ D hD hx hp

#print axioms physical_pull_diff
#print axioms activeDiff_iff
#print axioms Control.matched
#print axioms Control.final

end Kirchhoff.Gevrey.OrbitTaylor
