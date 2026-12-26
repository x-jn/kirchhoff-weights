module

public import Kirchhoff.Gevrey.ClippingTable

@[expose] public section

/-!
# The finite clipped fixed point

All hypotheses needed for the self-map apply on the full trial box.
The row lower bound is needed only when converting a fixed point into a
matched table and can be proved after choosing the integer schedule.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial
open scoped RealInnerProductSpace InnerProduct

variable {N K : ℕ} {w : ℕ → ℕ} {b : ℝ} {e : Node N w → Mode N → Plane}

section Continuity

variable {X : Type*} [TopologicalSpace X] {U : Set X}
  {T : X → ℕ → Mode N → Transfer} {g : X → Node N w → Mode N → ℕ → ℝ}
  {c : X → Table N w Pair}

theorem continuousOn_boundary (hb : 0 < b)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) U)
    (hg : ∀ x ∈ U, ∀ s i k, 1 ≤ g x s i k)
    (K : ℕ) (s : Node N w) (i : Mode N) {v : Plane} (hv : ‖v‖ = 1) :
    ContinuousOn (fun x => boundary b K (T x) (g x) s i v) U :=
  continuousOn_row (C := fun x j => T x j i) (w := fun x => g x s i) hb hv
    (fun j => hT j i) (hw s i) (fun x hx => hg x hx s i) _ _

theorem continuousOn_seeds (hb : 0 < b) (hc : ContinuousOn c U)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) U)
    (hg : ∀ x ∈ U, ∀ s i k, 1 ≤ g x s i k) (K : ℕ) (e : Node N w → Mode N → Plane) :
    ContinuousOn (fun x => seeds b K (T x) (g x) e (c x)) U := by
  refine continuousOn_pi.mpr fun s => continuousOn_pi.mpr fun i => ?_
  have hci := continuousOn_pi.mp (continuousOn_pi.mp hc s) i
  by_cases h : outerStamp K s i = stamp s
  · simp only [seeds, seed, ite_eq_left h]
    exact hci
  · simp only [seeds, seed, ite_eq_right h]
    exact continuousOn_forecast hb
      (continuousOn_bandBlock (C := fun x j => T x j i) (w := fun x => g x s i)
        (fun j => hT j i) (hw s i) (fun x hx => hg x hx s i) _ _) hci _

theorem continuousOn_assign (hb : 0 < b) (hc : ContinuousOn c U)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (hT' : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) U)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) U)
    (hg : ∀ x ∈ U, ∀ s i k, 1 ≤ g x s i k) (K : ℕ) (e : Node N w → Mode N → Plane) :
    ContinuousOn (fun x => assign b K (T x) (g x) e (c x)) U := by
  have hfill := Trial.fill_continuousOn (continuousOn_seeds hb hc hT hw hg K e) hT hT'
  refine continuousOn_pi.mpr fun s => continuousOn_pi.mpr fun i => ?_
  by_cases h : stamp s = stamp (anchor s i)
  · simp only [assign, ite_eq_left h]
    exact continuousOn_pi.mp (continuousOn_pi.mp hc (anchor s i)) i
  · simp only [assign, ite_eq_right h]
    exact continuousOn_pi.mp (continuousOn_pi.mp hfill s) i

end Continuity

variable {T : Table N w Pair → ℕ → Mode N → Transfer}
  {g : Table N w Pair → Node N w → Mode N → ℕ → ℝ}
  {c : Table N w Pair → Table N w Pair} {D : Data N w Pair} {x : Table N w Pair}

def Fixed (b : ℝ) (K : ℕ) (T : Table N w Pair → ℕ → Mode N → Transfer)
    (g : Table N w Pair → Node N w → Mode N → ℕ → ℝ)
    (e : Node N w → Mode N → Plane) (c : Table N w Pair → Table N w Pair)
    (x : Table N w Pair) : Prop :=
  assign b K (T x) (g x) e (c x) = x

theorem exists_fixed (hb : 0 < b) (hne : D.box.Nonempty) (hc : ContinuousOn c D.box)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) D.box)
    (hT' : ∀ k i, ContinuousOn (fun x => (T x k i).symm.toContinuousLinearMap) D.box)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) D.box)
    (hg : ∀ x ∈ D.box, ∀ s i k, 1 ≤ g x s i k)
    (ha : ∀ x ∈ D.box, ActiveBounds D (c x))
    (hp : ∀ x ∈ D.box, PropagationBounds D (seeds b K (T x) (g x) e (c x)) (T x)) :
    ∃ x ∈ D.box, Fixed b K T g e c x :=
  brouwer_fixed_point D.box_isCompact D.box_convex hne
    (continuousOn_assign hb hc hT hT' hw hg K e)
    (fun x hx => assign_mem (ha x hx) (hp x hx))

namespace Fixed

variable (h : Fixed b K T g e c x) {s t : Node N w} {i : Mode N}

include h

theorem active (hi : i.val ∈ activeAt (edge s)) : x s i = c x s i :=
  (congrFun (congrFun h s) i).symm.trans (assign_active hi)

theorem passive (hK : 0 < K) (hst : Step s t) (hi : i.val ∉ activeAt (edge s))
    (hn : ¬adjacent (outerStamp K (anchor s i) i) (stamp (anchor s i)) (stamp s)) :
    T x (stamp s) i (x s i) = x t i := by
  have he : T x (stamp s) i (assign b K (T x) (g x) e (c x) s i) =
      assign b K (T x) (g x) e (c x) t i := assign_passive hK hst hi hn
  rwa [show assign b K (T x) (g x) e (c x) = x from h] at he

theorem slow (hst : Step s t) (hi : i.val.1 < gen s) :
    T x (stamp s) i (x s i) = x t i := by
  have he : T x (stamp s) i (assign b K (T x) (g x) e (c x) s i) =
      assign b K (T x) (g x) e (c x) t i := assign_slow_step hst hi
  rwa [show assign b K (T x) (g x) e (c x) = x from h] at he

theorem value (hK : 0 < K) (s : Node N w) (i : Mode N) :
    x s i = propagate b (fun j => T x j i) (g x (anchor s i) i)
      (outerStamp K (anchor s i) i) (stamp (anchor s i))
      (e (anchor s i) i) (x (anchor s i) i) (stamp s) := by
  rw [h.active (anchor_mem s i)]
  exact (congrFun (congrFun h s) i).symm.trans (assign_eq_propagate hK _ _ _ _ _ _ _)

theorem external (hs : Selected b K (T x) (g x) e (c x)) :
    Selected b K (T x) (g x) e x := by
  intro s he i ha hp
  rw [h.active ha]
  exact hs s he i ha hp

theorem residual (hK : 0 < K) (hb : 0 < b) (he : ∀ s i, ‖e s i‖ = 1)
    (hs : Selected b K (T x) (g x) e (c x))
    (hst : Step s t) (hi : i.val ∉ activeAt (edge s)) :
    ‖T x (stamp s) i (x s i) - x t i‖ ≤
      max 1 ‖(T x (stamp s) i).toContinuousLinearMap‖ * (2 * ‖x (anchor s i) i‖) := by
  obtain ⟨hp, hx⟩ := anchor_external hi
  have hrow := h.external hs _ hp i (anchor_mem s i) hx
  rw [h.value hK s i, h.value hK t i, ← hst.anchor_eq hi, hst.stamp_eq]
  exact propagate_residual hb (he _ _) hrow _

theorem toMatches (hb : 0 < b) (he : ∀ s i, ‖e s i‖ = 1)
    (hs : Selected b K (T x) (g x) e (c x)) (hl : Safe b K (T x) (g x) e) :
    Matches c T x :=
  Trial.matches_of_fixed ((assign_exact hb he hs hl).symm.trans h)

end Fixed

end Kirchhoff.Cascade.Clipping
