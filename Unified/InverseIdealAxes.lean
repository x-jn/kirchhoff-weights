module

public import Unified.InverseIdeal
public import Unified.RestoreInput
public import Unified.RestoreAxes

@[expose] public section

/-!
# Active coordinates on the physical clock

The equivalence here has precisely the image of the active labels.
The deletion of the low axis in the ideal dynamics agrees with the
deletion in both readings of every trial state.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Finset

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

def activeAxis (e : Fin M) : c.ambient e ≃ ↥(activeAt e.val) :=
  Equiv.ofBijective (fun j => ⟨c.axisLabel e j,c.axis_active e j⟩) (by
    constructor
    · intro i j h
      exact (c.axisLabel e).injective (congrArg (fun l : ↥(activeAt e.val) => l.val) h)
    · intro l
      have hl := Eq.mp (congrArg (fun s : Finset Label => l.val ∈ s) (c.axis_map e)) l.property
      obtain ⟨j,_,hj⟩ := mem_map.mp hl
      exact ⟨j,Subtype.ext hj⟩)

theorem activeAxis_label (e : Fin M) (j : c.ambient e) :
    (c.activeAxis e j).val = c.axisLabel e j := rfl


theorem activeAxis_low (e : Fin M) (i : c.Time e) :
    Ideal.low (c.activeAxis e) (r (c.m.kind e)) (t (c.m.kind e)) i.val = c.inputAxis e i := by
  apply Subtype.ext
  change _ = c.omitted (c.stamp e i)
  rw [← c.axis_omit,Ideal.low,omitAxis,side]
  by_cases h : i.val ≤ 0
  · rw [ite_eq_left h,decide_eq_false h.not_gt]
    rfl
  · rw [ite_eq_right h,decide_eq_true (lt_of_not_ge h)]
    rfl

theorem activeAxis_input (e : Fin M) (i : c.Time e) :
    Ideal.input (c.activeAxis e) (CutFrame.axis (phase (c.m.kind e))) i.val =
      (c.retainActive e i : c.Axis e → ↥(activeAt e.val)) := by
  funext j
  apply Subtype.ext
  change _ = c.label e i j
  rw [← c.axis_retain,Ideal.input,retain,side]
  by_cases h : i.val ≤ 0
  · rw [ite_eq_left h,decide_eq_false h.not_gt]
    rfl
  · rw [ite_eq_right h,decide_eq_true (lt_of_not_ge h)]
    rfl


theorem activeAxis_chart (e : Fin M) (i : c.Time e) (x : c.Axis e → ℝ × ℝ) :
    Ideal.chart (c.activeAxis e) (CutFrame.axis (phase (c.m.kind e))) i.val x =
      ActiveSlots.pad (c.retainActive e i) x := by
  funext l
  by_cases hl : l = c.inputAxis e i
  · subst l
    rw [ActiveSlots.pad_off]
    · rw [← c.activeAxis_low]
      exact Ideal.chart_low ..
    · rintro ⟨j,hj⟩
      exact c.retain_ne_input e i j hj
  obtain ⟨j,rfl⟩ := c.retain_active_onto e i hl
  rw [ActiveSlots.pad_apply]
  have he := Ideal.chart_input (c.activeAxis e) (CutFrame.axis (phase (c.m.kind e))) i.val x j
  rw [c.activeAxis_input] at he
  exact he

theorem activeAxis_model {z : c.Path} (hz : c.Matches z) (e : Fin M) (i : c.Time e) :
    Ideal.chart (c.activeAxis e) (CutFrame.axis (phase (c.m.kind e))) i.val (z.1 e i) =
      c.activeChart z e i :=
  (c.activeAxis_chart e i _).trans (c.activeChart_eq hz e i).symm

end Kirchhoff.Unified.Stage.Restore.Clock
