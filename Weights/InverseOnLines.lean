module

public import Weights.InverseBands
public import Weights.InverseStep

@[expose] public section

/-!
# Physical endpoint equations and the prepared direction

The external endpoints are tested without centering. Only the two
global internal ends are centered at the moving reference. An empty
band at an internal endpoint gives exactly the marked eigenspace.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Module
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block along)
open Cascade.Directions (asPair line axis mem_line_iff_perp pull_ne_zero empty_band)
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
  (m : Layout K (Fin M)) (I : ∀ k, S k) (P Q : Periods S)

def center (B : m.States S) : m.States S := fun e i j =>
  if j = I (m.kind e) then B e i j else 0

omit [∀ k, Fintype (S k)] in
theorem center_continuous : Continuous (center m I) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold center
  by_cases h : j = I (m.kind e)
  · simp only [ite_eq_left h]
    exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply e))
  · simp only [ite_eq_right h]
    exact continuous_const

/-- Use identity transfers at the two internal ends. No condition
is needed on internal forms discarded in the matching process. -/
def FixedEnds (T : Bands m S) : Prop :=
  (∀ e : Fin M, M ≤ e.val + 1 → (T e (I (m.kind e))).1 = 1) ∧
  (∀ e : Fin M, e.val = 0 → (T e (I (m.kind e))).2 = 1)

structure OnLines (T : Bands m S) (B Z : m.States S) : Prop where
  right : ∀ e j, j ≠ I (m.kind e) →
    asPair.symm (Z e (last _ _) j) ∈ line (T e j).1 (along (Q (m.kind e) j) .future)
  left : ∀ e j, j ≠ I (m.kind e) →
    asPair.symm (Z e (first _ _) j) ∈ line (T e j).2 (along (P (m.kind e) j) .past)
  final : ∀ e : Fin M, M ≤ e.val + 1 →
    asPair.symm ((Z-B) e (last _ _) (I (m.kind e))) ∈
      ℝ ∙ along (Q (m.kind e) (I (m.kind e))) .future
  initial : ∀ e : Fin M, e.val = 0 →
    asPair.symm ((Z-B) e (first _ _) (I (m.kind e))) ∈
      ℝ ∙ along (P (m.kind e) (I (m.kind e))) .past

theorem unit_line {v : Euclidean} (hv : ‖v‖ = 1) :
    line 1 v = ℝ ∙ v := by
  rw [line,(empty_band hv).2.1]

variable {m I P Q} {T : Bands m S} {B Z : m.States S} {κ : ℝ}

omit [∀ k, Fintype (S k)] in
theorem Boundary.lines (h : Boundary m I (endForms m P Q T) (center m I B) Z)
    (ht : BandsClose m P Q T κ) (hf : FixedEnds m I T)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) :
    OnLines m I P Q T B Z := by
  constructor
  · intro e j hj
    have hz := h.1 e j (fun he => hj he.1)
    simp only [center,ite_eq_right hj,sub_zero,endForms,endRow_apply] at hz
    exact (mem_line_iff_perp (pull_ne_zero (ht e j).1
      ((hr _ _).endpoint .future).1)).mpr hz
  · intro e j hj
    have hz := h.2 e j (fun he => hj he.1)
    simp only [center,ite_eq_right hj,sub_zero,endForms,endRow_apply] at hz
    exact (mem_line_iff_perp (pull_ne_zero (ht e j).2.1
      ((hl _ _).endpoint .past).1)).mpr hz
  · intro e he
    have hz := h.1 e (I (m.kind e)) (fun hh => (not_lt_of_ge he) hh.2)
    simp only [center,endForms,endRow_apply] at hz
    have hv := ((hr (m.kind e) (I (m.kind e))).endpoint .future).1
    have hm := (mem_line_iff_perp (pull_ne_zero (ht e _).1 hv)).mpr hz
    rw [hf.1 _ he,unit_line hv] at hm
    exact hm
  · intro e he
    have hz := h.2 e (I (m.kind e)) (fun hh => (not_lt_of_ge he.le) hh.2)
    simp only [center,endForms,endRow_apply] at hz
    have hv := ((hl (m.kind e) (I (m.kind e))).endpoint .past).1
    have hm := (mem_line_iff_perp (pull_ne_zero (ht e _).2.1 hv)).mpr hz
    rw [hf.2 _ he,unit_line hv] at hm
    exact hm

omit [∀ k, Fintype (S k)] in
theorem OnLines.boundary (h : OnLines m I P Q T B Z)
    (ht : BandsClose m P Q T κ) (hf : FixedEnds m I T)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j)) :
    Boundary m I (endForms m P Q T) (center m I B) Z := by
  constructor
  · intro e j hj
    have hv := ((hr (m.kind e) j).endpoint .future).1
    apply (mem_line_iff_perp (pull_ne_zero (ht e j).1 hv)).mp
    by_cases he : j = I (m.kind e)
    · subst j
      have hle : M ≤ e.val+1 := le_of_not_gt (fun a => hj ⟨rfl,a⟩)
      rw [hf.1 _ hle,unit_line hv]
      simp only [center]
      exact h.final e hle
    · simp only [center,ite_eq_right he,sub_zero]
      exact h.right e j he
  · intro e j hj
    have hv := ((hl (m.kind e) j).endpoint .past).1
    apply (mem_line_iff_perp (pull_ne_zero (ht e j).2.1 hv)).mp
    by_cases he : j = I (m.kind e)
    · subst j
      have heq : e.val = 0 := Nat.eq_zero_of_not_pos (fun a => hj ⟨rfl,a⟩)
      rw [hf.2 _ heq,unit_line hv]
      simp only [center]
      exact h.initial e heq
    · simp only [center,ite_eq_right he,sub_zero]
      exact h.left e j he

end Kirchhoff.Weights.Inverse
