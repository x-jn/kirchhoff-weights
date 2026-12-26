module

public import Kirchhoff.Gevrey.StationaryNodes
public import Kirchhoff.Gevrey.Orbit

@[expose] public section

/-!
# Stationarity quantities for physical orbits

Only the active table entries enter the cost of a step. The omitted
entry is included and is identically zero on the same chart.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Filter Finset

variable {B : Box} {K : ℕ} {p : Pattern B K}

/-- The physical internal entry of a marked section. -/
def inner (o : Orbit p) (s : Node o.N o.w) : Gluing.Pair := o.x s (Active.core s)

/-- One bound simultaneously controls all active input differences
and the small additive error from the passive modes. -/
def activeCost (o : Orbit p) (s t : Node o.N o.w) : ℝ :=
  max (B.tol o.J (gen s)) ‖fun i : ↥(activeModes s) => o.x t i.val - o.x s i.val‖

theorem tol_le_activeCost (o : Orbit p) (s t : Node o.N o.w) :
    B.tol o.J (gen s) ≤ activeCost o s t := le_max_left _ _

theorem activeCost_nonneg (o : Orbit p) (s t : Node o.N o.w) : 0 ≤ activeCost o s t :=
  (Scale.tol_pos B.ha₀ o.J (gen s)).le.trans (tol_le_activeCost o s t)

theorem activeCost_bound (o : Orbit p) (s t : Node o.N o.w) (i : Mode o.N)
    (hi : i.val ∈ activeAt (edge s)) :
    ‖o.x t i - o.x s i‖ ≤ activeCost o s t :=
  (norm_le_pi_norm (fun k : ↥(activeModes s) => o.x t k.val - o.x s k.val)
    ⟨i,(mem_activeModes s i).2 hi⟩).trans (le_max_right _ _)

theorem activeCost_le (o : Orbit p) (s t : Node o.N o.w) {M : ℝ}
    (ht : B.tol o.J (gen s) ≤ M)
    (hi : ∀ i : Mode o.N, i.val ∈ activeAt (edge s) → ‖o.x t i - o.x s i‖ ≤ M) :
    activeCost o s t ≤ M := by
  apply max_le ht
  exact (pi_norm_le_iff_of_nonneg ((Scale.tol_pos B.ha₀ o.J (gen s)).le.trans ht)).mpr
    (fun i => hi i.val ((mem_activeModes s _).mp i.property))

theorem inner_le_activeCost (o : Orbit p) (s t : Node o.N o.w) (hc : chart s = chart t) :
    ‖inner o t - inner o s‖ ≤ activeCost o s t := by
  have he : Active.core s = Active.core t := by
    apply Subtype.ext
    change internal s = internal t
    rw [internal,internal,hc]
  rw [inner,inner,← he]
  exact activeCost_bound o s t _ (internal_active s)

/-- Small variation past an arbitrarily deep fixed cut. -/
def TV (p : Pattern B K) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ D : ℕ in atTop, ∀ᶠ o in Orbit.large p,
    ∀ (e : Fin (4*o.N)) (out : Bool),
      (∑ i ∈ Ico (start out D) (stop out (o.w (mark e out)) D),
        activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))) ≤ δ

/-- Uniformly bounded variation on the entire half. -/
def BoundedTV (p : Pattern B K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o in Orbit.large p,
    ∀ (e : Fin (4*o.N)) (out : Bool),
      (∑ i ∈ range (o.w (mark e out)),
        activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))) ≤ C

/-- Pointwise stationarity on the central third of either half. -/
def Central (p : Pattern B K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o in Orbit.large p, ∀ s t : Node o.N o.w, Step s t →
    chart s = chart t → Aligned.Central s → activeCost o s t ≤ C * B.tol o.J (gen s)

end Kirchhoff.Gevrey.Stationary
