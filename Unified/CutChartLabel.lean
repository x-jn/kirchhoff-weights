module

public import Unified.StagePeriodicInitial
public import Unified.RestoreLabels
public import Kirchhoff.Cascade.CutPeriods

@[expose] public section

/-!
# The moving marked point in the retained physical labels

The internal slot reads the high oscillator on either side of the
chart change. Every external slot lies outside the two-mode support.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes Forecast.Native

theorem included_initial (p : ℕ) [NeZero p] (tag : ℕ → Bool) (M : ℕ) (d : Bool)
    (q : Data) (z : Pair) (j : S (atIndex p tag M)) :
    included (atIndex p tag M) (q,Modal.Mark.read 0 z) j =
      initial (M+d.toNat) z (kept p tag M d j) := by
  by_cases hj : j = I _
  · subst j
    rw [included_internal,kept_internal,initial,ite_eq_left (high_support _)]
    rfl
  · have hn : kept p tag M d j ∉ supportAt (M+d.toNat) := by
      change kept p tag M d j ∉ ({low (M+d.toNat),high (M+d.toNat)} : Finset Label)
      intro h
      rw [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with hl | hh
      · exact kept_ne_low p tag M d j hl
      · exact hj (kept_injective p tag M d (hh.trans (kept_internal p tag M d).symm))
    rw [included_external _ hj,initial,ite_eq_right hn]

end Kirchhoff.Unified.Stage.Restore
