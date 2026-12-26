module

public import Damping.SparseBox
public import Unified.RestorePassage

@[expose] public section

/-!
# The physical comparison windows at all fixed-point parameters

The reciprocal frequency estimate and the budget of the selected
common clock imply the bound on the dimensionless damping.
-/

noncomputable section
namespace Damping.Sparse.FrequencyBox

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Waits

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β A L C : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {v U S H sign τ w m : ℕ → ℝ} {box : cl.Box} {Y : box.box → Run}

theorem drag (hf : FrequencyBox a R β A L C ω γ U S H) {i : Label} (hi : i ∈ support M) :
    0 ≤ Real.sqrt β * γ (ω i) ∧ Real.sqrt β * γ (ω i) ≤ |ω i| := by
  have hb := hf.boxes M 0
  have h := hb.shear hi
  have hu := freq_pos hb.schedule.rpos hb.schedule.apos (0/4)
  rw [Transfer.Modal.decay,Transfer.Modal.relative,abs_div,abs_of_pos hu] at h
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (hb.sign i hi),(div_le_div_iff_of_pos_right hu).mp h⟩

theorem windows (hf : FrequencyBox a R β A L C ω γ U cl.short cl.long)
    (h : cl.Passage a R β ω (fun i => Real.sqrt β * γ (ω i)) sign v τ w m
      (fun t : box.box => t.val) Y)
    (hs : ∀ j < cl.N, |sign j| = 1)
    (hm : ∀ t : box.box, ∀ j < cl.N, 0 ≤ cl.margin β t.val j) :
    cl.Windows a R β ω (fun i => Real.sqrt β * γ (ω i)) v Y := by
  have hb := hf.boxes M 0
  exact h.windows_box hb.schedule.apos hb.schedule.rpos hb.beta (fun _ hi => hf.drag hi) hs hm

end Damping.Sparse.FrequencyBox
