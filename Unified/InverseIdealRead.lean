module

public import Unified.InverseIdeal
public import Unified.InverseIdealFlow

@[expose] public section

/-!
# Exact readings of the three selected branches

Pulling a launched undamped arc through the section equivalence
produces the active state used in the finite-dimensional derivative.
Both the sample and each relevant transmission matrix use the same
prescribed branch time.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open Cascade.UniformInverse Weights.Inverse Damping.Arcs Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {L : Type} [DecidableEq L] {A : Finset L}
    {H T t : ℝ} {η : L → ℝ} {y w : L → ℝ → ℝ}
    {e : ι ≃ ↥A} {u : Axis r ≃ Axis k} {b : Cut r k}
    {n : ℤ} {p : Base ι} {x : Coords r}

def state (b : Cut r k) (p : Base ι) (n : ℤ) (x : Coords r) : Modal.State ι :=
  if n ≤ 0 then Mark.start (p,x) else Mark.start (b.target (p,x))

def readAt (e : ι ≃ ↥A) (u : Axis r ≃ Axis k) (n : ℤ)
    (y w : L → ℝ → ℝ) (t : ℝ) (j : Axis r) : ℝ × ℝ :=
  (y (input e u n j).val t,w (input e u n j).val t)


theorem pull_start (hf : b.frame = CutFrame.transport u)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n x)) :
    pull e y w 0 = state b p n x := by
  change reorder e (sample A y w 0) = _
  have ho (j : ↥A) (z : Modal.State ↥A) : orient j 1 z = z := by
    simp [orient]
  rw [hi,Damping.Arcs.start,ho]
  unfold state low
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn,ite_eq_left hn]
    refine (Trial.restore_equiv e _ _ _ _ _ _).trans ?_
    have h : (fun j => chart e u n x (e j)) = pad r x := by simp [chart,hn]
    rw [h]
    rfl
  · rw [ite_eq_right hn,ite_eq_right hn]
    refine (Trial.restore_equiv e _ _ _ _ _ _).trans ?_
    have h : (fun j => chart e u n x (e j)) = pad k (b.frame.symm x) := by simp [chart,hn,hf]
    rw [h]
    rfl


theorem sample_eq (hf : b.frame = CutFrame.transport u)
    (h : Bounded A p.1.1 H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = p.2 j)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n x))
    (ht : t ∈ Icc 0 T) (hs : t = b.time (tag n) (p,x)) :
    b.F p n x = readAt e u (n+1) y w t := by
  have hz : pull e y w t = Modal.flow p.1.1 p.2 (state b p n x) t :=
    pull_flow h he (pull_start hf hi) ht
  subst t
  funext j
  unfold F readAt input
  rcases lt_trichotomy n 0 with hn|hn|hn
  · rw [ite_eq_left (show n+1 ≤ 0 by omega)]
    have hg : tag n = 0 := ite_eq_left hn
    rw [hg] at hz ⊢
    rw [state,ite_eq_left hn.le] at hz
    exact congrArg (fun z : Modal.State ι => (z.1 j.val,z.2 j.val)) hz.symm
  · subst n
    rw [ite_eq_right (show ¬(0:ℤ)+1 ≤ 0 by omega)]
    rw [state,ite_eq_left le_rfl] at hz
    change b.frame (b.fly.map (p,x)) j = _
    rw [hf,CutFrame.transport_apply]
    exact congrArg (fun z : Modal.State ι => (z.1 (u j).val,z.2 (u j).val)) hz.symm

  · rw [ite_eq_right (show ¬ n+1 ≤ 0 by omega)]
    have hg : tag n = 2 := by simp [tag,hn.not_gt,hn.ne']
    rw [hg] at hz ⊢
    rw [state,ite_eq_right hn.not_ge] at hz
    change b.frame (b.right.map (b.target (p,x))) j = _
    rw [hf,CutFrame.transport_apply]
    exact congrArg (fun z : Modal.State ι => (z.1 (u j).val,z.2 (u j).val)) hz.symm

theorem operator_eq (hf : b.frame = CutFrame.transport u)
    (h : Bounded A p.1.1 H T 0 0 η 0 y w)
    (he : ∀ j, η (e j).val = p.2 j)
    (hi : sample A y w 0 = Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n x))
    (ht : t ∈ Icc 0 T) (hs : t = b.time (tag n) (p,x))
    {α : ℝ} {s : Axis r → Bool} {j : Axis r} (hj : Profile.weight α s n j < 1) :
    rowTransfer b u (tag n) j p x =
      Oop 0 (curve A p.1.1 T y) (η (input e u n j).val) t := by
  have hz := pull_operator h he (pull_start hf hi) ht (η (input e u n j).val)
  subst t
  rw [← hz]

  unfold state input
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have hg : tag n = 0 := ite_eq_left hn
    rw [hg,ite_eq_left hn.le,ite_eq_left hn.le,he]
    rfl
  · subst n
    simp [Profile.weight,Profile.distance] at hj
  · have hg : tag n = 2 := by simp [tag,hn.not_gt,hn.ne']
    rw [hg,ite_eq_right hn.not_ge,ite_eq_right hn.not_ge,he]
    rfl

end Kirchhoff.Unified.Stage.Ideal
