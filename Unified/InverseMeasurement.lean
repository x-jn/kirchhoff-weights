module

public import Unified.InverseShot
public import Weights.InverseObserved

@[expose] public section

/-!
# The finite physical data for the active map

The two starts in the old mixed comparison use the same passive
data. Only the second active input is rerun with the trial passive
data. Every comparison is at the measured stopping times.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Inverse Cascade Cascade.UniformInverse
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Bootstrap (Parameters)

variable {p M : ℕ} [NeZero p] {σ : Type}
    {a f g α B ε : ℝ} {b : Values p} {c : Cuts p σ}
    {m : Layout (K p σ) (Fin (M+1))}
    {q q' : Parameters m (ℝ × ℝ)}
    {Y₀ Y G : m.States S} {w : Fin (M+1) → ℤ → ℝ}

theorem OldComparisons.of_outputs
    (hB : 0 ≤ B) (hw : ∀ e (i : Times m e), 0 ≤ w e i.val)
    (h : ∀ e : Fin (M+1), e.val < M → ∀ i i' : Times m e, i'.val = i.val+1 →
      let k := m.kind e
      let v := activeParameter a f g b k (q e i)
      let s := Profile.weight α (Wiring.external I k) i.val
      ∃ Z : Space (S k), ObservedPair s (Y e i) (G e i) Z (w e i.val * B) ∧
        Observed ((c k).F v i.val)
          (fun j => rowTransfer (c k) (CutFrame.axis (phase k)) (Cut.tag i.val) j v)
          s (Y₀ e i) (Y e i) (Y₀ e i') Z ε) :
    OldComparisons a f g b c q Y₀ Y G w α B ε := by
  intro e he i i' hi
  obtain ⟨Z,h₁,h₂⟩ := h e he i i' hi
  obtain ⟨F,hx,hy,hm⟩ := h₂.mixed
  refine ⟨F,ε,le_rfl,hx,?_,hm⟩
  rw [hy]
  exact h₁.comparison (mul_nonneg (hw e i) hB)

theorem NewComparisons.of_outputs
    (hB : 0 ≤ B) (hw : ∀ e (i : Times m e), 0 ≤ w e i.val)
    (h : ∀ e : Fin (M+1), e.val = M → ∀ i i' : Times m e, i'.val = i.val+1 →
      let k := m.kind e
      let v' := activeParameter a f g b k (q' e i)
      ObservedPair (Profile.weight α (Wiring.external I k) i.val)
        (Y e i) (G e i) ((c k).F v' i.val (Y e i)) (w e i.val * B)) :
    NewComparisons a f g b c q' Y G w α B :=
  fun e he i i' hi => (h e he i i' hi).comparison (mul_nonneg (hw e i) hB)

end Kirchhoff.Unified.Stage
