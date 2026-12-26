module

public import Kirchhoff.Gevrey.ExactOrder
public import Kirchhoff.Gevrey.NecessaryLog

@[expose] public section

/-!
# Sharp thresholds for finite-time smooth breakdown

The negative directions use only smoothness, the equation and
unboundedness of M. In the positive directions the stronger
simultaneous conclusions come from the finite construction.
-/

noncomputable section
namespace Kirchhoff

open Gevrey.Scale

def LogBreakdown (p : ℝ) : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧ ∃ r : ℝ, 0 < r ∧ PhiData p r u₀ u₁

theorem LogBreakdown.gt_one {p : ℝ} (h : LogBreakdown p) : 1 < p := by
  obtain ⟨T,f,g,u,h,r,hr,hw⟩ := h
  by_contra! hp
  obtain ⟨C,hC⟩ := Necessary.log_bounded h.smooth h.positive hp hr hw
  obtain ⟨t,ht,hb⟩ := Necessary.unbounded_of_breakdown h C
  exact hb.not_ge (hC t ht)

theorem GevreyBreakdown.gt_one {s : ℝ} (hs : 0 < s) (h : GevreyBreakdown s) : 1 < s := by
  by_contra! hle
  obtain ⟨T,f,g,u,h,r,hr,hw⟩ := h.mono hs hle
  obtain ⟨C,hC⟩ := Necessary.analytic_bounded h.smooth h.positive hr hw
  obtain ⟨t,ht,hb⟩ := Necessary.unbounded_of_breakdown h C
  exact hb.not_ge (hC t ht)

theorem Gevrey.Scale.WithTrace.logBreakdown {p β E : ℝ} (h : WithTrace p β E) :
    LogBreakdown p := by
  obtain ⟨T,f,g,u,h,_,_,_,_,_,_,⟨r,hr,hw,_⟩,_⟩ := h
  exact ⟨T,f,g,u,h,r,hr,hw⟩

#print axioms LogBreakdown.gt_one
#print axioms GevreyBreakdown.gt_one
#print axioms Gevrey.Scale.WithTrace.logBreakdown

end Kirchhoff
