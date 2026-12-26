module

public import Unified.StageReturnBounds
public import Unified.RestoreClock
public import Weights.OldCutBox

@[expose] public section

/-!
# Duration of a signed visit away from the flight

The distance is measured from the last left return or the first
right return, according to the side. The small-gap hypothesis
excludes the flight, so no periodic time is assigned to that step.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade
open Cascade.MarkTemplates (Key Return Pair)
open Weights.CutReference (Four MovingMarks Room)
open Weights.Old (visitPeriod inputs)
open Weights.Coupled (nativePeriod)
open Stage.Restore (Clock side)
open Damping.Extension (cutDistance)
open Stage.Loss (modelGap)

variable {p M : ℕ} [NeZero p] {a f g β E ρ L μ C : ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P}

theorem stamp_index (c : Clock Bool p M) (e : Fin M) (i : c.Time e) :
    i.val = (c.stamp e i:ℤ) - ((c.center e.val+c.out e.val:ℕ):ℤ) := by
  rw [c.stamp_eq]
  change i.val = _ - ((c.center e.val+c.m.left e:ℕ):ℤ)
  have := i.property.1
  omega

theorem timer_visit {u s : ℕ} {i : ℤ} {d : Fin 4} {q : MovingMarks.Base d}
    (h : Weights.Old.EdgeBox X d ρ C) (hC : 0 ≤ C) (hμ : μ ≤ ρ)
    (hq : q ∈ inputs a f g β E d ρ) (hi : i = (s:ℤ) - (u:ℤ))
    (hg : modelGap μ u s < 1) :
    |(nativePeriod m P d (side i) q).duration - (visitPeriod X d q i).duration| ≤
      C * modelGap μ u s := by
  let n := cutDistance u s
  have hp : 0 < n := by
    by_contra hn
    have h₀ : cutDistance u s = 0 := Nat.eq_zero_of_not_pos hn
    simp [modelGap,h₀] at hg
  have ht : Real.exp (-ρ)^n ≤ modelGap μ u s := by
    rw [← Real.exp_natCast_mul,modelGap,Real.exp_le_exp]
    change (n:ℝ)*(-ρ) ≤ -μ * (n:ℝ)
    linarith only [mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℝ) n)]
  rw [abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hC)
  rcases le_or_gt s u with hu|hu
  · have he : n = u-s := ite_eq_left hu
    have hneg : i < 0 := by omega
    rw [show side i = false by simp [side,not_lt.mpr hneg.le],show i = -(n:ℤ) by omega]
    exact (h.left q hq n hp).1
  · have he : n = s-(u+1) := ite_eq_right hu.not_ge
    have hpos : 0 < i := by omega
    rw [show side i = true by simp [side,hpos],show i = (n:ℤ)+1 by omega]
    exact (h.right q hq n).1

end Kirchhoff.Unified.Forecast.Native
