module

public import Kirchhoff.Cascade.Schedule

@[expose] public section

/-!
# Dependence of the reinserted trial states and the propagation matrices

Both offsets vary with the same input table. The restored state is continuous
even at the boundary of the energy section. The transfer and its inverse
are continuous for every chronological index once the stopping times on
the actual steps are continuous.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Gluing Set

variable {N : ℕ} {w : ℕ → ℕ}

theorem inputState_continuous (β E : ℝ) (s : Node N w) :
    Continuous (fun x => inputState β E x s) := by
  have hB : Continuous (fun x : Table N w Pair => Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x) :=
    Data.terminal_continuous _
  have hG : Continuous (fun x : Table N w Pair => Data.terminal (ContinuousLinearMap.snd ℝ ℝ ℝ) x) :=
    Data.terminal_continuous _
  unfold inputState restore Modal.Mark.restore
  apply Continuous.prodMk <;> apply continuous_pi_iff.mpr <;> intro i
  · by_cases hi : i = markMode s <;> simp only [hi, ↓reduceIte] <;> fun_prop
  · by_cases hi : i = markMode s
    · simp only [hi, ↓reduceIte, Modal.Mark.margin]
      fun_prop
    · simp only [hi, ↓reduceIte]
      fun_prop

variable (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
  {U : Set (Table N w Pair)} {time : Table N w Pair → Node N w → ℝ}
  (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) U)

include ht

theorem trialTransfer_continuousOn (k : ℕ) (i : Mode N) :
    ContinuousOn (fun x => (trialTransfer β E ω σ time x k i).toContinuousLinearMap) U := by
  by_cases hk : k < offset w (4 * N)
  · obtain ⟨s, t, h, rfl⟩ := step_at (w := w) (N := N) hk
    simp_rw [trialTransfer_step β E ω σ time _ h i]
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_transfer (b := fun x : U =>
        β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x.val)
      (ρ := fun _ : U => rates ω σ s) (z := fun x : U => inputState β E x.val s)
      (T := fun x : U => time x.val s) i
      (continuous_const.sub ((Data.terminal_continuous _).comp continuous_subtypeVal))
      continuous_const ((inputState_continuous β E s).comp continuous_subtypeVal)
      (continuousOn_iff_continuous_domRestrict.mp (ht s t h))
  · simp only [trialTransfer, outgoing, dite_eq_right hk]
    exact continuousOn_const

theorem trialTransfer_symm_continuousOn (k : ℕ) (i : Mode N) :
    ContinuousOn (fun x => (trialTransfer β E ω σ time x k i).symm.toContinuousLinearMap) U := by
  simp_rw [← ContinuousLinearMap.inverse_equiv]
  intro x hx
  exact (contDiffAt_map_inverse (n := 1) (trialTransfer β E ω σ time x k i)).continuousAt
    |>.comp_continuousWithinAt
      (f := fun y => (trialTransfer β E ω σ time y k i).toContinuousLinearMap)
      (trialTransfer_continuousOn β E ω σ ht k i x hx)

end Kirchhoff.Cascade.Trial
