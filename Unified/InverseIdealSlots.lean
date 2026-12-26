module

public import Unified.InverseIdealRead
public import Unified.ArcObserved

@[expose] public section

/-! # Slot reading of the ideal outputs and their external derivatives -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open Cascade.UniformInverse Weights.Inverse Damping.Arcs Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {L : Type} [DecidableEq L] {A : Finset L}
    {H T t : ℝ} {η : L → ℝ} {y w : L → ℝ → ℝ}
    {e : ι ≃ ↥A} {u : Axis r ≃ Axis k} {b : Cut r k}
    {n : ℤ} {p : Base ι} {x : Coords r}


omit [DecidableEq L] in
theorem slots (e : ι ≃ ↥A) (u : Axis r ≃ Axis k) (n : ℤ) (α : ℝ) (s : Axis r → Bool) :
    Arc.Slots (low e r k n) (input e u n) (input e u (n+1)) (chart e u n)
      (Profile.weight α s n) := by
  refine ⟨input_ne e u n,fun _ => external e u n,chart_input e u n,?_⟩
  intro v w l hl
  obtain ⟨j,rfl⟩ := input_of_ne e u n hl
  rw [chart_input,chart_input]
  exact norm_le_pi_norm (v-w) j

theorem readings (hf : b.frame = CutFrame.transport u)
    (h : Bounded A p.1.1 H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = p.2 j)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n x))
    (ht : t ∈ Icc 0 T) (hs : t = b.time (tag n) (p,x))
    (α : ℝ) (s : Axis r → Bool) :
    b.F p n x = Arc.readSlots (input e u (n+1)) (sample A y w t) ∧
    ∀ j, Profile.weight α s n j < 1 →
      rowTransfer b u (tag n) j p x =
        Oop 0 (curve A p.1.1 T y) (η (input e u n j).val) t :=
  ⟨sample_eq hf h he hi ht hs,fun _ => operator_eq hf h he hi ht hs⟩

end Kirchhoff.Unified.Stage.Ideal
