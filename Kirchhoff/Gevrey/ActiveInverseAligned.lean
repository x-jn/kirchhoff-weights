module

public import Kirchhoff.Gevrey.ActiveInversePhysical
public import Kirchhoff.Gevrey.AlignedOld

@[expose] public section

/-!
# Comparing two active tables on the shortened prefix

The earlier marked equation is identical after pullback. No equation
from the full terminal end is imposed at the shortened end. Exterior
projections of both solutions pull back because the artificial endpoint
has no exterior slot.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.MarkedFrames Cascade.EdgeTypes
open Cascade.Gluing (Pair)
open Aligned
open scoped Classical

variable {B : Box} {K J R m W L N N' n : ℕ} {w v v' : ℕ → ℕ} {p : Pattern B K}
    {η C b : ℝ}

/-- The initial equation on the physical internal pair, before
subtracting any other trial. -/
def Starts (p : Pattern B K) (x : Table N v Pair) : Prop :=
  ∀ s : Node N v, edge s = 0 → index s = 0 →
    let k := kind p.p p.tag s.1
    ((frames p.P k (I k)).symm (x s (core s) - p.x k (-(v 0:ℤ)) (I k))).2 = 0

theorem Solution.starts {x : Table N v Pair} {Φ : Boundary N v}
    {r u : Wiring.Table v (kind p.p p.tag) S}
    (h : Solution I (frames p.P) (frames p.Q) B.α (Scale.eps J) p.jac
      (rowsOf I (kind_card p.p p.tag) Φ)
      (targetsOf I (kind_card p.p p.tag) (p.data J R N v) Φ)
      (gap (p.data J R N v)) r u)
    (hfix : ∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      x s i = corrected I (kind_card p.p p.tag) (p.data J R N v) u s i) :
    Starts p x := by
  intro s he hs
  let k := kind p.p p.tag s.1
  have ht : (Wiring.time s).val = -(v 0:ℤ) := by
    rw [Wiring.index_time,he,hs,Nat.cast_zero,zero_sub]
  have ht' : Wiring.time s = UniformInverse.first _ _ := by
    apply Subtype.ext
    rw [Wiring.index_time,hs,Nat.cast_zero,zero_sub]
    rfl
  have href : (p.data J R N v).ref s (core s) = p.x k (-(v 0:ℤ)) (I k) := by
    rw [core_eq (I := I) (kind_card p.p p.tag),← ht]
    exact Reference.sample_apply I (kind_card p.p p.tag) (fun k i => p.x k i) s (I k)
  change ((frames p.P k (I k)).symm (x s (core s) - p.x k (-(v 0:ℤ)) (I k))).2 = 0
  rw [hfix s _ (internal_active s),corrected_core (kind_card p.p p.tag),href,
    add_sub_cancel_left,Wiring.sample,ht']
  exact h.initial _ he

theorem SelectedOf.congr_active {x y : Table N v Pair} {Φ : Boundary N v}
    (hy : SelectedOf Φ y)
    (hfix : ∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) → x s i = y s i) :
    SelectedOf Φ x := by
  intro s hs i hi he
  rw [hfix s i hi]
  exact hy s hs i hi he

variable (P : Plan m W L N w v) (Q : Plan m W L N' w v')

def pull (x : Table N v Pair) : Table L w Pair :=
  fun s i => x (P.embed s) (P.embedMode i)

def pullLines (Φ : Boundary N v) : Boundary L w :=
  fun s i => Φ (P.embed s) (P.embedMode i)

theorem pull_core (s : Node L w) : P.embedMode (core s) = core (P.embed s) := by
  apply Subtype.ext
  exact (P.internal_embed s).symm

theorem Starts.pullback {x : Table N v Pair} (hx : Starts p x) (hm : 0 < m) :
    Starts p (pull P x) := by
  intro s he hs
  have hp := hx (P.embed s) he ((P.index_zero_iff s).mpr hs)
  rw [P.past 0 hm,← pull_core P s] at hp
  exact hp

theorem pull_join {x : Table N v Pair} (hj : ∀ s t, Join s t → x s = x t) :
    ∀ s t, Join s t → pull P x s = pull P x t := by
  intro s t h
  funext i
  exact congrFun (hj _ _ (P.join h)) (P.embedMode i)

theorem pull_omitted {x : Table N v Pair}
    (ho : ∀ s, ∀ i : Mode N, i.val = omitted s → x s i = 0) :
    ∀ s, ∀ i : Mode L, i.val = omitted s → pull P x s i = 0 := by
  intro s i hi
  exact ho _ _ (hi.trans (P.omitted_embed s).symm)

theorem selected_embed (p : HalfStay.Route) (s : Node L w) (i : Mode L) :
    selected p (P.embed s) (P.embedMode i) = selected p s i := by
  simp only [selected,P.val_embedMode,P.chart_embed,switchSide,P.index_zero_iff]

theorem Close.pullback {Φ : Boundary N v} {r : HalfStay.Route} (h : Close r Φ η) :
    Close r (pullLines P Φ) η := by
  intro s hs i hi he
  have hh := h (P.embed s) (P.endpoint_external hs hi he) (P.embedMode i) hi
    (by rw [P.chart_embed]; exact he)
  rw [selected_embed P] at hh
  exact hh

theorem SelectedOf.pullback {x : Table N v Pair} {Φ : Boundary N v} (h : SelectedOf Φ x) :
    SelectedOf (pullLines P Φ) (pull P x) := by
  intro s hs i hi he
  exact h (P.embed s) (P.endpoint_external hs hi he) (P.embedMode i) hi
    (by rw [P.chart_embed]; exact he)


theorem Starts.subtract {x y : Table L w Pair} (hx : Starts p x) (hy : Starts p y)
    (e : Wiring.Edge L) (he : e.val = 0) :
    ((frames p.P (kind p.p p.tag e) (I _)).symm
      ((x-y) (left w e) (core (left w e)))).2 = 0 := by
  let k := kind p.p p.tag e
  let z := p.x k (-(w 0:ℤ)) (I k)
  let A := (frames p.P k (I k)).symm
  have h₁ : (A (x (left w e) (core (left w e)) - z)).2 = 0 :=
    hx (left w e) he (Wiring.index_first e)
  have h₂ : (A (y (left w e) (core (left w e)) - z)).2 = 0 :=
    hy (left w e) he (Wiring.index_first e)
  change (A (x (left w e) (core (left w e)) - y (left w e) (core (left w e)))).2 = 0
  rw [← sub_sub_sub_cancel_right _ _ z,map_sub,Prod.snd_sub,h₁,h₂,sub_self]

/-- All nonlocal input to the active estimate is confined to the
exterior-line error. At recent labels it suffices to bound the two
endpoint norms, with no difference estimate on their projections. -/
theorem PhysicalEstimate.aligned (h : PhysicalEstimate p η n C)
    {x : Table N v Pair} {y : Table N' v' Pair} {Φ : Boundary N v} {Ψ : Boundary N' v'}
    {D : Data N v Pair} {D' : Data N' v' Pair}
    (hw : ∀ j, n ≤ w j) (hm : 0 < m)
    (hx : x ∈ D.box) (hy : y ∈ D'.box)
    (hsx : Starts p x) (hsy : Starts p y)
    (hpx : SelectedOf Φ x) (hpy : SelectedOf Ψ y)
    (hc : Close p.route Φ η) (hn : ∀ s i z, ‖Φ s i z‖ ≤ ‖z‖) (hb : 0 ≤ b)
    (hr : StepDefect I (kind_card p.p p.tag) p.jac (pull P x - pull Q y) b)
    (hl : ∀ s, Endpoint s → ∀ i : Mode L, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) →
      ‖pullLines P Φ s i - pullLines Q Ψ s i‖ * ‖pull Q y s i‖ ≤ b ∨
        ‖pull P x s i‖ + ‖pull Q y s i‖ ≤ b)
    (hT : ∀ s : Node L w, Final s → ‖pull P x s (core s) - pull Q y s (core s)‖ ≤ b) :
    ∀ s, ∀ i : Mode L, i.val ∈ activeAt (edge s) →
      ‖pull P x s i - pull Q y s i‖ ≤ C*b := by
  have hjo := pull_join P hx.2.2.2
  have hjo' := pull_join Q hy.2.2.2
  have ho := pull_omitted P (D.omitted_zero hx)
  have ho' := pull_omitted Q (D'.omitted_zero hy)
  have hstart := (hsx.pullback P hm).subtract (hsy.pullback Q hm)
  have hline := (hpx.pullback P).line_difference (hpy.pullback Q)
    (fun s i z => hn (P.embed s) (P.embedMode i) z) hl
  refine h L w hw (pullLines P Φ) (pull P x - pull Q y) b (hc.pullback P) hb ?_ ?_ hr hline hstart ?_
  · intro s t hj
    rw [Pi.sub_apply,Pi.sub_apply,hjo s t hj,hjo' s t hj]
  · intro s i hi
    rw [Pi.sub_apply,Pi.sub_apply,ho s i hi,ho' s i hi,sub_self]
  · intro e he
    exact hT (right w e) ⟨he,Wiring.index_last e⟩

#print axioms Solution.starts
#print axioms PhysicalEstimate.aligned

end Kirchhoff.Gevrey.ActiveInverse
