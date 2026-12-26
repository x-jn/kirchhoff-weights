module

public import Kirchhoff.Gevrey.OrbitLocalInput

@[expose] public section

/-!
# Recovering the true internal increments

For two consecutive steps in one chart the output comparison of the
full flows applies to the internal label. The order of the difference
is reversed to use chronological increments.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Trial Filter
open EdgeTypes (kind I S kind_card)
open Gluing (Pair)

variable {B : Box} {K : ℕ} {p : Pattern B K}

open ArcStability (Adjacent Result returned)

private theorem core_label (o : Orbit p) {s t : Node o.N o.w} (h : Step s t) :
    (IdealSlot.targetActive p h (I (kind p.p p.tag s.1))).val = Active.core t := by
  exact Subtype.ext (IdealSlot.target_internal p h)

/-- Difference of the physical internal outputs minus the difference
of the ideal internal outputs. -/
theorem result_internal (o : Orbit p) {s t u : Node o.N o.w}
    {C δ D : ℝ} (hst : Step s t) (htu : Step t u) (hc : chart t = chart u)
    (h : Result o o s t t u C δ D) :
    ‖(inner o u - inner o t) - (nominalCore o t - nominalCore o s)‖ ≤ δ * D := by
  let i := IdealSlot.targetActive p hst (I (kind p.p p.tag s.1))
  let j := IdealSlot.targetActive p htu (I (kind p.p p.tag t.1))
  have hi : i.val = Active.core t := core_label o hst
  have hj : j.val = Active.core u := core_label o htu
  have hv : i.val.val = j.val.val := by
    rw [hi, hj]
    change internal t = internal u
    rw [internal, internal, hc]
  have hne : i.val ≠ markMode t := (IdealSlot.target_mem p hst _).2
  have ho := h.output i j hv hne
  have he : nominalCore o s = returned o s i := IdealSlot.map_eq o hst _
  have he' : nominalCore o t = returned o t j := IdealSlot.map_eq o htu _
  rw [hi, hj, ← he, ← he'] at ho
  rw [← norm_neg, neg_sub, show nominalCore o t - nominalCore o s - (inner o u - inner o t) =
    inner o t - inner o u - (nominalCore o s - nominalCore o t) by abel]
  exact ho

theorem adjacent_internal (o : Orbit p) {s t u : Node o.N o.w} {C δ L : ℝ}
    (ha : Adjacent p L C δ o.J)
    (hst : Step s t) (htu : Step t u) (h₁ : chart s = chart t) (h₂ : chart t = chart u)
    (ht : |p.nominal o.x s - p.nominal o.x t| ≤ L * activeCost o s t) :
    ‖(inner o u - inner o t) - (nominalCore o t - nominalCore o s)‖ ≤
      δ * activeCost o s t := by
  refine result_internal o hst htu h₂ (ha o rfl s t u hst htu h₁ h₂ _
    (activeCost_nonneg ..) (tol_le_activeCost ..) ?_ ht)
  intro i hi
  rw [norm_sub_rev]
  exact activeCost_bound o s t i hi

#print axioms result_internal
#print axioms adjacent_internal

end Kirchhoff.Gevrey.Stationary
