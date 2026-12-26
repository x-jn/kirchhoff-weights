module

public import Kirchhoff.Gevrey.StationaryOrbitData

@[expose] public section

/-!
# Geometric tails of the active coordinates on the full trial set

The limiting chart on the two adjacent sides of a mark is shared.
No recurrence on the passive coordinates is used.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Real Filter Scale
open Cascade.EdgeTypes (I kind_card)

variable {B : Box} {K : ℕ} {p : Pattern B K} {C : ℝ}

structure Tails (p : Pattern B K) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  core : ∀ (o : Orbit p) (s : Node o.N o.w),
    ‖inner o s - o.data.marked (chart s)‖ ≤ eps o.J + C * fade B.α (Trial.depth s)
  outer : ∀ (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N),
    i.val ∈ activeAt (edge s) → i.val ≠ internal s →
      ‖o.x s i‖ ≤ (C+1)*fade B.α (Trial.depth s)

theorem exists_tails (p : Pattern B K) : ∃ C, Tails p C := by
  obtain ⟨C,hC,hx⟩ := EdgeSampling.converges p.family.continued p.family.rate
  have aux (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N)
      (hi : i.val ∈ activeAt (edge s)) (ho : i.val ≠ omitted s) :
      ‖o.x s i - (if i.val = internal s then o.data.marked (chart s) else 0)‖ ≤
        o.data.scale s i + C * fade B.α (Trial.depth s) := by
    have hr := Reference.estimate_mode (kind_card p.p p.tag) (p.family.joined o.N)
      p.family.left p.family.right hx s i hi ho
    apply (norm_sub_le_norm_sub_add_norm_sub _ (o.data.ref s i) _).trans
    refine add_le_add (o.data.active o.mem s i hi ho) ?_
    rw [norm_sub_rev]
    apply hr.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg B.hαμ.le) (Nat.cast_nonneg _))) hC
  refine ⟨C,hC,?_,?_⟩
  · intro o s
    have hh := aux o s (Active.core s) (internal_active s) (internal_ne_omitted s)
    rw [Data.scale, ite_eq_left (show (Active.core s).val = internal s from rfl),
      ite_eq_left (show (Active.core s).val = internal s from rfl)] at hh
    exact hh
  · intro o s i hi he
    by_cases ho : i.val = omitted s
    · rw [o.data.omitted_zero o.mem s i ho,norm_zero]
      exact mul_nonneg (by positivity) (fade_pos _ _).le
    have hh := aux o s i hi ho
    rw [Data.scale, ite_eq_right he, ite_eq_right he, sub_zero] at hh
    change ‖o.x s i‖ ≤ eps o.J * fade B.α (Trial.depth s) + _ at hh
    apply hh.trans
    linarith only [mul_le_mul_of_nonneg_right (eps_le_one o.J)
      (fade_pos B.α (Trial.depth s)).le]


namespace Tails

/-- The two endpoint increments in a deep interval inherit this
estimate directly from the rough trial bounds. -/
theorem close (h : Tails p C) (o : Orbit p) {s t : Node o.N o.w}
    (hc : chart s = chart t) {D : ℕ} (hs : D ≤ Trial.depth s) (ht : D ≤ Trial.depth t) :
    ‖inner o t - inner o s‖ ≤ 2*(C+1) * (eps o.J + fade B.α D) := by
  have hh := h.core o s
  rw [hc,norm_sub_rev] at hh
  apply (norm_sub_le_norm_sub_add_norm_sub _ (o.data.marked (chart t)) _).trans
  apply (add_le_add (h.core o t) hh).trans
  linarith only [mul_le_mul_of_nonneg_left (fade_mono B.hα.le hs) h.nonneg,
    mul_le_mul_of_nonneg_left (fade_mono B.hα.le ht) h.nonneg,
    mul_nonneg h.nonneg (eps_pos o.J).le, fade_pos B.α D]

/-- Only the internal increment needs an additional dynamical argument. -/
theorem cost (h : Tails p C) (o : Orbit p) {s t : Node o.N o.w}
    (he : edge s = edge t) (hc : chart s = chart t) {D : ℕ}
    (hs : D ≤ Trial.depth s) (ht : D ≤ Trial.depth t) :
    activeCost o s t ≤ ‖inner o t - inner o s‖ +
      2*(C+1)*fade B.α D + B.tol o.J (gen s) := by
  have hC := h.nonneg
  have hT := tol_pos B.ha₀ o.J (gen s)
  have hF := fade_pos B.α D
  have hc' : 0 ≤ C+1 := by positivity
  apply activeCost_le o s t
  · exact le_add_of_nonneg_left (by positivity)
  intro i hi
  refine le_add_of_le_of_nonneg ?_ hT.le
  by_cases h' : i.val = internal s
  · have h₁ : i = Active.core s := Subtype.ext h'
    have h₂ : i = Active.core t := by
      apply Subtype.ext
      change i.val = internal t
      rw [h',internal,internal,hc]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold inner
    rw [← h₁,← h₂]
  · have h'' : i.val ≠ internal t := by rwa [internal,← hc]
    have hi' : i.val ∈ activeAt (edge t) := he ▸ hi
    refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    apply (norm_sub_le ..).trans
    apply (add_le_add (h.outer o t i hi' h'') (h.outer o s i hi h')).trans
    linarith only [mul_le_mul_of_nonneg_left (fade_mono B.hα.le hs) hc',
      mul_le_mul_of_nonneg_left (fade_mono B.hα.le ht) hc']

theorem coarse (h : Tails p C) (o : Orbit p) {s t : Node o.N o.w}
    (he : edge s = edge t) (hc : chart s = chart t) :
    activeCost o s t ≤ 6*(C+1)+1 := by
  have hC := h.nonneg
  have h₀ := Nat.zero_le (Trial.depth s)
  have h₁ := Nat.zero_le (Trial.depth t)
  apply (h.cost o he hc h₀ h₁).trans
  have ht := (tol_le_eps B.ha o.J (gen s)).trans (eps_le_one o.J)
  change B.tol o.J (gen s) ≤ 1 at ht
  linarith only [h.close o hc h₀ h₁,ht,
    mul_le_mul_of_nonneg_left (eps_le_one o.J) (show 0 ≤ C+1 by positivity),
    mul_le_mul_of_nonneg_left (fade_le_one B.hα.le 0) (show 0 ≤ C+1 by positivity)]

end Tails


end Kirchhoff.Gevrey.Stationary
