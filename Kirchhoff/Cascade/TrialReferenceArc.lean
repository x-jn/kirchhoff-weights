module

public import Kirchhoff.Cascade.TrialIdeal

@[expose] public section

/-!
# Ideal returns from arbitrary reference tables

The reference can have different internal entries at the two copies of a
join. Restoring a marked point ignores the omitted pair at the input. Only
the extracted chart is needed to compare ideal arcs with the reference flow.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Trial ReturnResidual Modal Modal.Mark Factors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {o : ι}
  {N p : ℕ} [NeZero p] {w : ℕ → ℕ} {s : Node N w}

/-- Two assignments agreeing away from the mark give the same velocity
margin and the same restored state. -/
theorem restore_congr (β E : ℝ) {x y : Mark.Chart ι}
    (h : ∀ i, i ≠ o → x i = y i) :
    Mark.margin β E 0 0 o x = Mark.margin β E 0 0 o y ∧
      Mark.restore β E 0 0 o x = Mark.restore β E 0 0 o y := by
  have hs (c : Pair → ℝ) : (∑ i ∈ Finset.univ.erase o, c (x i)) =
      ∑ i ∈ Finset.univ.erase o, c (y i) :=
    Finset.sum_congr rfl fun i hi => congrArg c (h i (Finset.mem_erase.mp hi).1)
  have hm : Mark.margin β E 0 0 o x = Mark.margin β E 0 0 o y := by
    unfold Mark.margin
    rw [hs (fun z => z.1 ^ 2), hs (fun z => z.2 ^ 2)]
  refine ⟨hm, ?_⟩
  apply Prod.ext <;> funext i <;> by_cases hi : i = o
  all_goals simp [Mark.restore, hm, hi, h]

theorem profile_reference_all (x : Table N w Pair) (A : ReturnResidual.Parameters ι)
    (s : Node N w) (o : ι) (i : Axis o) (hc : Fintype.card (Axis o) = slotCount (edge s)) :
    let e := profileEquiv s o i hc
    let q := ActiveSlots.extract (profileSlot s i hc) (x s)
    Mark.margin A.1.1 A.1.2 0 0 (activeMark s) (fun j => x s j.val) = inputRad (o := o) (A,q) ∧
      ∀ τ, reorder e (ideal A.1.1 A.1.2 x s (A.2 ∘ e.symm) τ) = Mark.arc (A,q) τ := by
  intro e q
  have h₀ : e o = activeMark s := profileEquiv_omitted ..
  have h (j : ι) (hj : j ≠ o) : x s (e j).val = pad o q j := by
    let j' : Axis o := ⟨j,hj⟩
    change x s (profileEquiv s o i hc j'.val).val = pad o q j'.val
    rw [profileEquiv_kept, pad_apply]
    rfl
  obtain ⟨hm, hz⟩ := restore_congr A.1.1 A.1.2
    (x := fun j => x s (e j).val) (y := pad o q) h
  constructor
  · rw [← h₀, margin_equiv]
    exact hm
  · intro τ
    unfold ideal
    rw [flow_reorder e A.1.1 (η := A.2) (by simp), ← h₀]
    have hi : reorder e (Mark.restore A.1.1 A.1.2 0 0 (e o) (fun j => x s j.val)) =
        start (A,q) := (restore_equiv e A.1.1 A.1.2 0 0 o (fun j => x s j.val)).trans hz
    rw [hi]
    rfl

theorem switch_margin_all (x : Table N w Pair) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 = 0) :
    Mark.margin β E 0 0 (activeMark s) (fun j => x s j.val) =
      inputRad (o := switchOmission s) (switchParams β E a f g b s, switchCoords x s hs) :=
  (profile_reference_all x (switchParams β E a f g b s) s (switchOmission s)
    (switchInternal s) (Trial.switch_count s hs)).1

theorem switch_ideal_all (x : Table N w Pair) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 = 0) (τ : ℝ) :
    reorder (switchEquiv s hs) (ideal β E x s (idealRates a (Ω a f g b) s) τ) =
      Mark.arc (switchParams β E a f g b s, switchCoords x s hs) τ := by
  rw [← switch_rates β E a f g b s hs]
  exact (profile_reference_all x (switchParams β E a f g b s) s (switchOmission s)
    (switchInternal s) (Trial.switch_count s hs)).2 τ

theorem planar_margin_all (x : Table N w Pair) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 ≠ 0) :
    Mark.margin β E 0 0 (activeMark s) (fun j => x s j.val) =
      inputRad (o := (0 : Fin 2)) (planarParams β E a f g b s, planarCoords x s hs) :=
  (profile_reference_all x (planarParams β E a f g b s) s (0 : Fin 2)
    planarInternal (Trial.planar_count s hs)).1

theorem planar_ideal_all (x : Table N w Pair) (β E a f g : ℝ) (b : Values p)
    (s : Node N w) (hs : edge s % 2 ≠ 0) (τ : ℝ) :
    reorder (planarEquiv s hs) (ideal β E x s (idealRates a (Ω a f g b) s) τ) =
      Mark.arc (planarParams β E a f g b s, planarCoords x s hs) τ := by
  rw [← planar_rates β E a f g b s hs]
  exact (profile_reference_all x (planarParams β E a f g b s) s (0 : Fin 2)
    planarInternal (Trial.planar_count s hs)).2 τ

end Kirchhoff.Cascade.TrialArc
