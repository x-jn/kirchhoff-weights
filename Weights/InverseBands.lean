module

public import Weights.InverseLines
public import Kirchhoff.Cascade.TrialCriterion

@[expose] public section

/-!
# Endpoint forms for the actual band products

The covector is a Euclidean unit normal pulled back to the two physical
coordinates. This construction uses the same normalized direction as
the passive propagation and requires no independent orientation choices.
An empty band is represented by the identity, including at internal
slots, where its form is discarded at a join.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Cascade.MarkedFrames
open Cascade.Trial.Active (Periods)
open Cascade.Directions (asPair asPair_bound asPair_symm_bound axis line perp
  Op perp_axis norm_perp pull_ne_zero continuous_perp affine_boundary)
open scoped InnerProductSpace

abbrev Euclidean := Cascade.Directions.Plane

/-- The perpendicular projection in physical pair coordinates. -/
def endRow (T : Op) (v : Euclidean) : Plane →L[ℝ] ℝ :=
  (perp T v).comp asPair.symm.toContinuousLinearMap

theorem endRow_apply (T : Op) (v : Euclidean) (x : Plane) :
    endRow T v x = perp T v (asPair.symm x) := rfl

theorem endRow_norm {T : Op} {v : Euclidean} (hd : T.det = 1) (hv : ‖v‖ = 1) :
    1 ≤ ‖endRow T v‖ ∧ ‖endRow T v‖ ≤ 2 := by
  have hp := norm_perp (pull_ne_zero hd hv)
  constructor
  · rw [← hp]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (endRow T v).le_opNorm (asPair x)
    rw [endRow_apply,ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (asPair_bound x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [endRow_apply]
    have h := (perp T v).le_opNorm (asPair.symm x)
    rw [hp,one_mul] at h
    exact h.trans (asPair_symm_bound x)

theorem endRow_iff {T : Op} {v : Euclidean} (hd : T.det = 1) (hv : ‖v‖ = 1)
    (a x : Plane) :
    endRow T v x = -endRow T v a ↔ asPair.symm (a+x) ∈ line T v := by
  rw [map_add,affine_boundary (pull_ne_zero hd hv)]
  rfl

theorem endRow_close {T : Op} {v : Euclidean} {κ : ℝ}
    (hd : T.det = 1) (hv : ‖v‖ = 1) (hc : ‖axis T v - v‖ ≤ κ) :
    1 ≤ ‖endRow T v‖ ∧
      ∃ x, endRow T v x = 0 ∧ ‖x - asPair v‖ ≤ κ := by
  refine ⟨(endRow_norm hd hv).1,asPair (axis T v),?_,?_⟩
  · rw [endRow_apply,ContinuousLinearEquiv.symm_apply_apply,perp_axis]
  · rw [← map_sub]
    exact (asPair_bound _).trans hc

variable {W : Type*} [TopologicalSpace W]

theorem endRow_continuous {T : W → Op} {v : Euclidean} (hT : Continuous T)
    (hd : ∀ t, (T t).det = 1) (hv : ‖v‖ = 1) :
    Continuous (fun t => endRow (T t) v) :=
  (continuous_perp hT continuous_const (fun t => pull_ne_zero (hd t) hv)).clm_comp
    (continuous_const (y := asPair.symm.toContinuousLinearMap))

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    (m : Layout K (Fin M)) (P Q : Periods S)

abbrev Bands (m : Layout K (Fin M)) (S : K → Type*) :=
  ∀ e : Fin M, S (m.kind e) → Op × Op

def endForms (T : Bands m S) : Forms m S := fun e j =>
  (endRow (T e j).1 (along (Q (m.kind e) j) .future),
   endRow (T e j).2 (along (P (m.kind e) j) .past))

/-- The two directions at an endpoint belong to the adjacent marks,
with future and past ordered as in the matching equations. -/
def BandsClose (T : Bands m S) (κ : ℝ) : Prop :=
  ∀ e j, (T e j).1.det = 1 ∧ (T e j).2.det = 1 ∧
    ‖axis (T e j).1 (along (Q (m.kind e) j) .future) -
        along (Q (m.kind e) j) .future‖ ≤ κ ∧
    ‖axis (T e j).2 (along (P (m.kind e) j) .past) -
        along (P (m.kind e) j) .past‖ ≤ κ

variable {m P Q} {κ : ℝ}

omit [∀ k, Fintype (S k)] in
theorem BandsClose.lines {T : Bands m S} (h : BandsClose m P Q T κ)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) :
    LinesClose m (frames P) (frames Q) (endForms m P Q T) κ := by
  intro e j
  obtain ⟨hd,hf,ha,hb⟩ := h e j
  simp only [frames,markFrame_first,markFrame_second]
  exact ⟨endRow_close hd ((hr _ _).endpoint .future).1 ha,
    endRow_close hf ((hl _ _).endpoint .past).1 hb⟩

omit [∀ k, Fintype (S k)] in
theorem endForms_continuous {T : W → Bands m S} (ht : Continuous T)
    (h : ∀ t, BandsClose m P Q (T t) κ)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) :
    Continuous fun t => endForms m P Q (T t) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have hj : Continuous (fun t => T t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp ht)
  exact (endRow_continuous hj.fst (fun t => (h t e j).1)
    ((hr _ _).endpoint .future).1).prodMk
    (endRow_continuous hj.snd (fun t => (h t e j).2.1) ((hl _ _).endpoint .past).1)

end Kirchhoff.Weights.Inverse
