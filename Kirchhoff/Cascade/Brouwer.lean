module

public import Kirchhoff.Cascade.BrouwerSimplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Compact convex fixed points

This form of the Brouwer fixed point theorem suffices for the finite
system of matching equations. The reduction to the simplex works even
without a dimension bound. For a finite cover by balls, normalized
distance weights define a continuous map to a simplex. The image of
the associated barycentre is within the covering radius of that
barycentre at a simplex fixed point.
-/

noncomputable section

open Finset Metric

namespace Kirchhoff.Cascade

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Brouwer

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A finite net of centres in the set gives an approximate fixed point. -/
theorem approx_of_net {s : Set E} (hc : Convex ℝ s) {f : E → E}
    (hf : ContinuousOn f s) (hm : Set.MapsTo f s s) {ε : ℝ} (a : I → E)
    (ha : ∀ i, a i ∈ s) (hnet : ∀ y ∈ s, ∃ i, dist y (a i) < ε) :
    ∃ x ∈ s, dist x (f x) < ε := by
  classical
  let b (p : I → ℝ) := ∑ i, p i • a i
  have hb : Continuous b := continuous_finsetSum univ
    (fun i _ => (continuous_apply i).smul continuous_const)
  have hb_mem : Set.MapsTo b (simplexSet I) s :=
    fun _ hp => hc.sum_mem (fun i _ => hp.1 i) hp.2 (fun i _ => ha i)
  let w (x : E) (i : I) := max (ε - dist (f x) (a i)) 0
  let W (x : E) := ∑ i, w x i
  have hw (x : E) (i : I) : 0 ≤ w x i := le_max_right _ _
  have hW (x : E) (hx : x ∈ s) : 0 < W x := by
    obtain ⟨i, hi⟩ := hnet (f x) (hm hx)
    exact sum_pos' (fun j _ => hw x j)
      ⟨i, mem_univ _, lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)⟩
  have hwc (i : I) : ContinuousOn (fun x => w x i) s :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_const.sub (hf.domRestrict.dist continuous_const)).max continuous_const)
  have hWc : ContinuousOn W s := continuousOn_finsetSum univ (fun i _ => hwc i)
  let g (x : E) (i : I) := w x i / W x
  have hgc : ContinuousOn g s := continuousOn_pi.mpr
    (fun i => (hwc i).div hWc (fun x hx => (hW x hx).ne'))
  have hg_mem : Set.MapsTo g s (simplexSet I) := by
    intro x hx
    refine ⟨fun i => div_nonneg (hw x i) (hW x hx).le, ?_⟩
    simp only [g, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (hW x hx).ne'
  obtain ⟨p, hp, hpeq⟩ := simplex (hgc.comp hb.continuousOn hb_mem) (hg_mem.comp hb_mem)
  let x := b p
  have hx : x ∈ s := hb_mem hp
  have hsupp : ∀ i, p i ≠ 0 → a i ∈ ball (f x) ε := by
    intro i hi
    have he : g x i = p i := congrFun hpeq i
    rw [mem_ball, dist_comm]
    by_contra h
    have hzero : w x i = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
    exact hi (he.symm.trans (by simp [g, hzero]))
  let t := univ.filter (fun i => p i ≠ 0)
  have hsum : ∑ i ∈ t, p i = 1 := (sum_filter_ne_zero _).trans hp.2
  have hmem : ∑ i ∈ t, p i • a i ∈ ball (f x) ε :=
    (convex_ball (f x) ε).sum_mem (fun i _ => hp.1 i) hsum
      (fun i hi => hsupp i (mem_filter.mp hi).2)
  have hb_eq : ∑ i ∈ t, p i • a i = x := by
    apply sum_filter_of_ne
    intro i _ hpi hzero
    exact hpi (by rw [hzero, zero_smul])
  rw [hb_eq] at hmem
  exact ⟨x, hx, mem_ball.mp hmem⟩

end Brouwer

/-- A continuous self-map of a nonempty compact convex set has a fixed
point. The map only has to be continuous on that set. -/
theorem brouwer_fixed_point {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s)
    (hne : s.Nonempty) {f : E → E} (hf : ContinuousOn f s) (hm : Set.MapsTo f s s) :
    ∃ x ∈ s, f x = x := by
  apply Brouwer.fixed_of_approx hs hne hf
  intro ε he
  obtain ⟨t, ht, htne, hts, hcov⟩ := Brouwer.net hs hne he
  let _ := ht.fintype
  let _ : Nonempty t := htne.to_subtype
  exact Brouwer.approx_of_net hc hf hm (ε := ε) (fun x : t => x.val)
    (fun x => hts x.property) hcov

/-- Fixed point form for updates defined only on the trial set. -/
theorem brouwer_fixed_point_subtype {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s)
    (hne : s.Nonempty) {f : s → s} (hf : Continuous f) : ∃ x : s, f x = x := by
  classical
  let F (x : E) := if hx : x ∈ s then (f ⟨x, hx⟩).val else x
  have he (x : E) (hx : x ∈ s) : F x = (f ⟨x, hx⟩).val := dite_eq_left hx
  have hF : ContinuousOn F s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : s.domRestrict F = fun x : s => (f x).val := funext (fun x => he _ x.property)
    rw [h]
    exact continuous_subtypeVal.comp hf
  have hm : Set.MapsTo F s s := by
    intro x hx
    rw [he x hx]
    exact (f ⟨x, hx⟩).property
  obtain ⟨x, hx, hfix⟩ := brouwer_fixed_point hs hc hne hF hm
  exact ⟨⟨x, hx⟩, Subtype.ext ((he x hx).symm.trans hfix)⟩

end Kirchhoff.Cascade
