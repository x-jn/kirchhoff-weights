module

public import Kirchhoff.Gevrey.ClippingRadial

@[expose] public section

/-!
# Brouwer with an extra cap on lines and on each passive side

A fixed point is obtained using just one-step slow bounds, positivity of
the divisors, and the active solve on the prescribed trial box. The
extra caps can then be removed using estimates at that one solution.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial

variable {N K : ℕ} {w : ℕ → ℕ} {χ b : ℝ} {R : ℕ → ℝ} {D : Data N w Pair}
    {T : Table N w Pair → ℕ → Mode N → Transfer}
    {g : Table N w Pair → Node N w → Mode N → ℕ → ℝ}
    {c : Table N w Pair → Table N w Pair} {e : Node N w → Mode N → Plane}
    {x : Table N w Pair}

def RadialFixed (R : ℕ → ℝ) (b : ℝ) (K : ℕ) (T : Table N w Pair → ℕ → Mode N → Transfer)
    (g : Table N w Pair → Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair → Table N w Pair)
    (x : Table N w Pair) : Prop :=
  radial R (assign b K (T x) (g x) e (c x)) = x

/-- A solution with both auxiliary caps, prior to any long-transfer
or phase estimates. -/
structure CappedFixed (D : Data N w Pair) (χ b : ℝ) (K : ℕ)
    (T : Table N w Pair → ℕ → Mode N → Transfer)
    (g : Table N w Pair → Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair → Table N w Pair)
    (x : Table N w Pair) : Prop where
  box : x ∈ D.box
  bounds : ActiveBounds D (c x)
  selected : ClampedSelected χ b K (T x) (g x) e (c x)
  fixed : RadialFixed D.R b K T g e c x

theorem continuousOn_radial_assign (hb : 0 < b) (hR : ∀ j, 0 < D.R j)
    (hc : ContinuousOn c D.box)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) D.box)
    (hT' : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) D.box)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) D.box)
    (hg : ∀ x ∈ D.box, ∀ s i k, 1 ≤ g x s i k) (K : ℕ) (e : Node N w → Mode N → Plane) :
    ContinuousOn (fun x => radial D.R (assign b K (T x) (g x) e (c x))) D.box :=
  (continuous_radial hR).comp_continuousOn (continuousOn_assign hb hc hT hT' hw hg K e)

theorem exists_radialFixed (hb : 0 < b) (hne : D.box.Nonempty) (hR : ∀ j, 0 < D.R j)
    (hc : ContinuousOn c D.box)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) D.box)
    (hT' : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) D.box)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) D.box)
    (hg : ∀ x ∈ D.box, ∀ s i k, 1 ≤ g x s i k)
    (ha : ∀ x ∈ D.box, ActiveBounds D (c x)) (hp : ∀ x ∈ D.box, Slow D (T x))
    (K : ℕ) (e : Node N w → Mode N → Plane) :
    ∃ x ∈ D.box, RadialFixed D.R b K T g e c x :=
  brouwer_fixed_point D.box_isCompact D.box_convex hne
    (continuousOn_radial_assign hb hR hc hT hT' hw hg K e)
    (fun x hx => radial_assign_mem hR (ha x hx) (hp x hx))

theorem exists_cappedFixed (hb : 0 < b) (hne : D.box.Nonempty) (hR : ∀ j, 0 < D.R j)
    (hc : ContinuousOn c D.box)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) D.box)
    (hT' : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) D.box)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) D.box)
    (hg : ∀ x ∈ D.box, ∀ s i k, 1 ≤ g x s i k)
    (ha : ∀ x ∈ D.box, ActiveBounds D (c x))
    (hs : ∀ x ∈ D.box, ClampedSelected χ b K (T x) (g x) e (c x))
    (hp : ∀ x ∈ D.box, Slow D (T x)) :
    ∃ x, CappedFixed D χ b K T g e c x := by
  obtain ⟨x,hx,h⟩ := exists_radialFixed hb hne hR hc hT hT' hw hg ha hp K e
  exact ⟨x,hx,ha x hx,hs x hx,h⟩

/-- Bounds on the *raw*, unscaled output, imposed only on a fixed
solution. The range is restricted to nodes from the actual passive side. -/
def RawBounds (R : ℕ → ℝ) (b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair) : Prop :=
  ∀ s i, stamp s ≠ stamp (anchor s i) →
    ‖assign b K T g e c s i‖ ≤ R i.val.1

namespace RadialFixed

variable (h : RadialFixed R b K T g e c x) {s t : Node N w} {i : Mode N}

include h

theorem active (hi : i.val ∈ activeAt (edge s)) : x s i = c x s i := by
  have hv := (congrFun (congrFun h s) i).symm
  rwa [radial_active hi, assign_active hi] at hv

theorem at_anchor (hs : stamp s = stamp (anchor s i)) :
    x s i = x (anchor s i) i := by
  have hv := (congrFun (congrFun h s) i).symm
  rw [radial_anchor hs, assign, ite_eq_left hs, ← h.active (anchor_mem s i)] at hv
  exact hv

theorem value (hK : 0 < K) (hs : stamp s ≠ stamp (anchor s i)) :
    x s i = scale R (assign b K (T x) (g x) e (c x)) (anchor s i) i •
      propagate b (fun j => T x j i) (g x (anchor s i) i)
        (outerStamp K (anchor s i) i) (stamp (anchor s i))
        (e (anchor s i) i) (x (anchor s i) i) (stamp s) := by
  have hv := (congrFun (congrFun h s) i).symm
  rw [radial_away hs, assign_eq_propagate hK, ← h.active (anchor_mem s i)] at hv
  exact hv

/-- Away from the two possible switch endpoints all passive recurrences
hold exactly, even if both caps are active. -/
theorem passive (hst : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hs : stamp s ≠ stamp (anchor s i)) (ht : stamp t ≠ stamp (anchor s i)) :
    T x (stamp s) i (x s i) = x t i := by
  have hv : T x (stamp s) i (assign b K (T x) (g x) e (c x) s i) =
      assign b K (T x) (g x) e (c x) t i := by
    rw [assign, ite_eq_right hs, assign, ite_eq_right
      (show stamp t ≠ stamp (anchor t i) by rwa [← hst.anchor_eq hi])]
    exact Trial.fill_passive hst hi
  have hd := radial_transfer (R := R) hst hi hs ht hv
  rwa [show radial R (assign b K (T x) (g x) e (c x)) = x from h] at hd

theorem slow (hst : Step s t) (hi : i.val.1 < gen s) :
    T x (stamp s) i (x s i) = x t i := by
  have hs := slow_after_anchor hi
  exact h.passive hst (slow_inactive hi) hs.ne' (by rw [hst.stamp_eq]; omega)

theorem mismatch (hst : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hf : T x (stamp s) i (x s i) ≠ x t i) :
    gen s ≤ i.val.1 ∧
      (stamp s = stamp (anchor s i) ∨ stamp t = stamp (anchor s i)) := by
  refine ⟨le_of_not_gt (fun hslow => hf (h.slow hst hslow)), ?_⟩
  by_contra! hn
  exact hf (h.passive hst hi hn.1 hn.2)

theorem toFixed (hR : ∀ j, 0 < R j) (hr : RawBounds R b K (T x) (g x) e (c x)) :
    Fixed b K T g e c x :=
  (radial_eq hR hr).symm.trans h

end RadialFixed

theorem Fixed.toRadialFixed (h : Fixed b K T g e c x) (hx : x ∈ D.box)
    (hR : ∀ j, 0 < D.R j) : RadialFixed D.R b K T g e c x := by
  unfold RadialFixed
  rw [show assign b K (T x) (g x) e (c x) = x from h]
  exact radial_eq_of_passive hR (D.passive hx)

theorem Fixed.toCappedFixed (h : Fixed b K T g e c x) (hx : x ∈ D.box)
    (hR : ∀ j, 0 < D.R j) (ha : ActiveBounds D (c x))
    (hs : ClampedSelected χ b K (T x) (g x) e (c x)) :
    CappedFixed D χ b K T g e c x :=
  ⟨hx, ha, hs, h.toRadialFixed hx hR⟩

namespace CappedFixed

variable (h : CappedFixed D χ b K T g e c x)

include h

theorem external : ClampedSelected χ b K (T x) (g x) e x := by
  intro s he i ha hp
  rw [h.fixed.active ha]
  exact h.selected s he i ha hp

theorem erase (hR : ∀ j, 0 < D.R j) (hχ : 0 < χ)
    (hr : RawBounds D.R b K (T x) (g x) e (c x))
    (hd : WithinClamp χ b K (T x) (g x) e) :
    Fixed b K T g e c x ∧ Clipping.Selected b K (T x) (g x) e (c x) :=
  ⟨h.fixed.toFixed hR hr, h.selected.toSelected hχ hd⟩

theorem toMatches (hR : ∀ j, 0 < D.R j) (hχ : 0 < χ) (hb : 0 < b)
    (he : ∀ s i, ‖e s i‖ = 1)
    (hr : RawBounds D.R b K (T x) (g x) e (c x))
    (hd : WithinClamp χ b K (T x) (g x) e) (hl : Safe b K (T x) (g x) e) :
    Matches c T x := by
  obtain ⟨hf,hs⟩ := h.erase hR hχ hr hd
  exact hf.toMatches hb he hs hl

end CappedFixed

end Kirchhoff.Cascade.Clipping
