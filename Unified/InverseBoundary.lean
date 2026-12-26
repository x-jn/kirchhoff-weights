module

public import Unified.StageSlot
public import Weights.InverseClosed

@[expose] public section

/-!
# The three kinds of endpoint datum

The external endpoint of a new cut is controlled by the short wait.
An old endpoint is computed on its original line and is tested using
the change of the normalized axis. At an internal global end the
coordinate adjusted for the center is tested, without a decay factor.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade.UniformInverse Weights.Inverse Module
open Cascade.Directions (Op asPair line axis)
open Cascade.MarkedFrames (Block along)
open Cascade.Trial.Active (Periods)
open Cascade.Wiring (external external_other external_internal)
open Kirchhoff.Unified.Stage.Passive (Slot)
open scoped Classical

variable {K : Type} {S : K → Type} {M : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}
    {P Q : Periods S} {T : Bands m S} {X Y : m.States S}
    {α B κ : ℝ} {w : Fin M → ℤ → ℝ}

namespace Passive.Slot

def scale (i : Slot m I) (α : ℝ) := Real.exp (-α * Profile.distance i.time.val)

/-- The first alternative is used in the a priori estimate on all
edges and in the extension argument on the last edge. -/
def Reference (i : Slot m I) (P Q : Periods S) (T : Bands m S)
    (Y : m.States S) (r w : ℝ) : Prop :=
  r ≤ w ∨ ∃ U : Op, U.det = 1 ∧ asPair.symm (i.active Y) ∈ line U (i.vector P Q) ∧
    r * ‖axis U (i.vector P Q) - axis (i.product T) (i.vector P Q)‖ ≤ w

theorem comparison (i : Slot m I) {r : ℝ} (hB : 0 ≤ B) (hc : BandsClose m P Q T κ)
    (hsize : ‖asPair.symm (i.active Y)‖ ≤ B * r * i.scale α)
    (href : i.Reference P Q T Y r (w i.edge i.time.val)) :
    EndComparison (i.product T) (i.vector P Q) (0-i.active Y)
      (width m I α w i.edge i.time.val i.pair * B) := by
  have hscale : 0 ≤ i.scale α := (Real.exp_pos _).le
  have hwidth : width m I α w i.edge i.time.val i.pair =
      w i.edge i.time.val * i.scale α := by
    rw [width,Profile.weight,Profile.exponent,external_other _ i.external]
    rfl
  rw [hwidth]
  rcases href with h | ⟨U,hd,hl,he⟩
  · apply EndComparison.fresh (i.det hc)
    rw [zero_sub,map_neg,norm_neg]
    exact hsize.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hB) hscale).trans_eq (by ring))
  · refine EndComparison.old hd hl ((mul_le_mul_of_nonneg_right hsize (norm_nonneg _)).trans ?_)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hB) hscale
    linarith only [hh]

end Passive.Slot


def ShiftedEnd (v : Euclidean) (x y : Plane) (r : ℝ) : Prop :=
  ∃ b : Plane, asPair.symm (y-b) ∈ ℝ ∙ v ∧ ‖asPair.symm (x-b)‖ ≤ r

theorem shifted_end {v : Euclidean} {x y : Plane} {r : ℝ} {A : Op}
    (hv : ‖v‖ = 1) (hd : A.det = 1) (he : A = 1) (hs : ShiftedEnd v x y r) :
    EndComparison A v (x-y) r := by
  obtain ⟨b,hb,hr⟩ := hs
  exact EndComparison.moving_center hd (by rw [he,unit_line hv]; exact hb) hr

theorem boundary_comparisons (hB : 0 ≤ B) (hc : BandsClose m P Q T κ)
    (hf : FixedEnds m I T)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hi : ∀ e : Fin M, e.val = 0 → let j := I (m.kind e)
      ShiftedEnd (along (P (m.kind e) j) .past) (X e (first _ _) j) (Y e (first _ _) j)
        (w e (-(m.left e:ℤ)) * B))
    (ho : ∀ e : Fin M, M ≤ e.val+1 → let j := I (m.kind e)
      ShiftedEnd (along (Q (m.kind e) j) .future) (X e (last _ _) j) (Y e (last _ _) j)
        (w e ((m.right e:ℤ)+1) * B))
    (hx : ∀ i : Slot m I, ∃ r : ℝ, ‖asPair.symm (i.active Y)‖ ≤ B * r * i.scale α ∧
      i.Reference P Q T Y r (w i.edge i.time.val)) :
    EndComparisons m I P Q α w T Y X B := by
  constructor
  · intro e j hj
    by_cases he : j = I (m.kind e)
    · subst j
      have h : M ≤ e.val+1 := le_of_not_gt fun hlt => hj ⟨rfl,hlt⟩
      simp only [center,ite_true,width,Profile.weight,Profile.exponent,external_internal,
        Bool.false_eq_true,ite_false,neg_zero,zero_mul,Real.exp_zero,mul_one]
      exact shifted_end ((hr _ _).endpoint .future).1 (hc _ _).1 (hf.1 e h) (ho e h)
    · rw [center,ite_eq_right he]
      let i : Slot m I := ⟨e,j,he,true⟩
      obtain ⟨r,hs,hr⟩ := hx i
      exact i.comparison (w := w) hB hc hs hr
  · intro e j hj
    by_cases he : j = I (m.kind e)
    · subst j
      have h : e.val = 0 := Nat.eq_zero_of_not_pos fun hlt => hj ⟨rfl,hlt⟩
      simp only [center,ite_true,width,Profile.weight,Profile.exponent,external_internal,
        Bool.false_eq_true,ite_false,neg_zero,zero_mul,Real.exp_zero,mul_one]
      exact shifted_end ((hl _ _).endpoint .past).1 (hc _ _).2.1 (hf.2 e h) (hi e h)
    · rw [center,ite_eq_right he]
      let i : Slot m I := ⟨e,j,he,false⟩
      obtain ⟨r,hs,hr⟩ := hx i
      exact i.comparison (w := w) hB hc hs hr

end Kirchhoff.Unified.Stage
