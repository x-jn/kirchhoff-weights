module

public import Kirchhoff.Cascade.CutBranches
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# The three chronological pieces of a cut

The window on the right is tested after undoing the prescribed linear
identification. That transformation is exactly the change of numbering
of the retained physical pairs.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc.FromCuts

open Set Trial ReturnResidual Modal Modal.Mark Factors BoundedContinuousFunction
open MarkTemplates (active)

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w} {d : Data N w Pair}
  {D m v r β E ε : ℝ}

theorem guard_safe {ι : Type} [Fintype ι] [DecidableEq ι] {o k : ι}
    {c : Branch o k} {z : Params o} (h : Cut.Guard c z D m v r) : Safe c z D m r :=
  ⟨h.safe.source, by nlinarith [h.safe.margin], h.safe.window, h.safe.duration⟩

theorem read_frame (s : Node N w) (j : Fin 4)
    (hc : Fintype.card (Axis (CutFrame.r j)) = slotCount (edge s))
    (hc' : Fintype.card (Axis (CutFrame.k j)) = slotCount (edge s))
    (y : Table N w Pair) :
    (CutFrame.frame j).symm (readAt s (CutFrame.inside false j) hc y) =
      readAt s (CutFrame.inside true j) hc' y := by
  funext i
  obtain ⟨i,rfl⟩ := (CutFrame.axis j).surjective i
  rw [CutFrame.frame_symm_apply, Equiv.symm_apply_apply]
  exact congrArg (y s) (CutFrame.slot_compatibility j s hc hc' i).symm

/-- For a step of the trial table the sign of its local time determines
the correct source section, destination section and physical duration. -/
theorem atEdge_of_windows {e : EdgeData}
    {c : Cut (CutFrame.r e.1) (CutFrame.k e.1)}
    {x : ℤ →ᵇ Coords (CutFrame.r e.1)}
    (h : Step s t) (hc : Fintype.card (Axis (CutFrame.r e.1)) = slotCount (edge s))
    (hf : c.frame = CutFrame.frame e.1)
    (hw : c.Windows (Cut.params β E (active e)) x D m v r ε)
    (hε : 0 ≤ ε)
    (hd : ∀ y ∈ segments d,
      ‖readAt s (CutFrame.inside false e.1) hc y - x (Wiring.time s).val‖ ≤ ε) :
    AtEdge s t e β E d D m v r (fun y =>
      c.time (Cut.tag (Wiring.time s).val) (Cut.params β E (active e),
        readAt s (CutFrame.inside false e.1) hc y)) := by
  let n := (Wiring.time s).val
  have ht : (Wiring.time t).val = n + 1 := Wiring.step_time h
  have h0 (j : ℤ) : ‖x j - x j‖ ≤ ε := by simpa using hε
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hs : side s = false := decide_eq_false (show ¬0 < n by omega)
    have ht' : side t = false := decide_eq_false (show ¬0 < (Wiring.time t).val by omega)
    rw [AtEdge, hs, ht']
    refine ⟨c.left, hc, (hw.left n hn _ (h0 n)).speed, ?_, ?_⟩
    · exact fun y hy => guard_safe (hw.left n hn _ (hd y hy))
    · intro y
      rw [show Cut.tag (Wiring.time s).val = 0 by exact ite_eq_left hn]
      rfl
  · have hs : side s = false := decide_eq_false (show ¬0 < n by omega)
    have ht' : side t = true := decide_eq_true (show 0 < (Wiring.time t).val by omega)
    have hn' : (Wiring.time s).val = 0 := hn
    rw [AtEdge, hs, ht']
    refine ⟨c.fly, hc, (hw.middle _ (h0 0)).speed, ?_, ?_⟩
    · rw [hn'] at hd
      exact fun y hy => guard_safe (hw.middle _ (hd y hy))
    · intro y
      rw [hn']
      rfl
  · have hs : side s = true := decide_eq_true hn
    have ht' : side t = true := decide_eq_true (show 0 < (Wiring.time t).val by omega)
    have hc' : Fintype.card (Axis (CutFrame.k e.1)) = slotCount (edge s) :=
      (Fintype.card_congr (CutFrame.axis e.1).symm).trans hc
    have hr (y : Table N w Pair) :
        c.frame.symm (readAt s (CutFrame.inside false e.1) hc y) =
          readAt s (CutFrame.inside true e.1) hc' y := by
      rw [hf, read_frame s e.1 hc hc']
    rw [AtEdge, hs, ht']
    refine ⟨c.right, hc', (hw.right n hn _ (h0 n)).speed, ?_, ?_⟩
    · intro y hy
      rw [← hr]
      exact guard_safe (hw.right n hn _ (hd y hy))
    · intro y
      have htag : Cut.tag (Wiring.time s).val = 2 := by
        change Cut.tag n = 2
        simp [Cut.tag, hn.ne', not_lt.mpr hn.le]
      rw [htag, ← hr]
      rfl

end Kirchhoff.Cascade.TrialArc.FromCuts
