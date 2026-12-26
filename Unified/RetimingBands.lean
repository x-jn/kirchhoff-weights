module

public import Unified.RetimingClock
public import Damping.SparseProducts

@[expose] public section

/-!
# Products of the retimed old bands

Both past and future products depend only on the extra counts strictly
before the terminal mark.  If a degenerate past band starts past its
inner end then its product is empty on both clocks.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Op)
open Weights.Phase

variable {σ : Type} {p M : ℕ} {c c' : Clock σ p M}
    (h : Retiming c c') {e e' : ℕ → ℕ}

/-- Caller-facing constructor for two tables of extra outgoing returns. -/
theorem of_outgoing (htag : c.tag = c'.tag) (hs : c.short = c'.short)
    (hl : c.long = c'.long) (ha : c.out = outgoing c.short c.long e)
    (hb : c'.out = outgoing c'.short c'.long e') (he : ∀ j < M, e j = e' j) :
    Retiming c c' := by
  refine ⟨htag, hs, hl, fun j hj => ?_⟩
  rw [ha, hb, hs, hl, outgoing, outgoing, he j hj]

private theorem past_agree {V H : ℕ → ℝ} {l : Label} (he : ∀ j < M, e j = e' j)
    (hl : introEdge l ≤ M) (K : ℕ) (T : Label → ℕ → Op) :
    pastProduct V H e' K T l = pastProduct V H e K T l := by
  unfold pastProduct pastStart pastStop
  by_cases hs : 4 * (l.1-K) ≤ M
  · rw [middle_agree he hl, middle_agree he hs]
  have ht : introEdge l ≤ 4 * (l.1-K) := hl.trans (le_of_not_ge hs)
  simp only [travel, Nat.sub_eq_zero_of_le ((middle_strict V H e).monotone ht),
    Nat.sub_eq_zero_of_le ((middle_strict V H e').monotone ht), Cascade.Products.segment_zero]

private theorem future_agree {V H : ℕ → ℝ} {l : Label} (he : ∀ j < M, e j = e' j)
    (hl : removeEdge l + 1 ≤ M) (K : ℕ) (T : Label → ℕ → Op) :
    futureProduct V H e' K M T l = futureProduct V H e K M T l := by
  unfold futureProduct futureStart futureStop
  rw [middle_agree he hl, middle_agree he (show endMark K M l ≤ M from min_le_right _ _)]

variable [NeZero p]

private theorem band_extras (c : Clock σ p M) (he : ∀ j < M, e j = e' j)
    (K : ℕ) (T : Label → ℕ → Op) :
    c.bandProducts e' K T = c.bandProducts e K T := by
  classical
  funext m j
  unfold Clock.bandProducts
  split
  · rfl
  next hj =>
    have hr := (kept_remove p c.tag m.val (j := j) hj).2
    have hl := (kept_intro p c.tag m.val (j := j) hj).2
    have hr' : removeEdge (kept p c.tag m.val true j) + 1 ≤ M := by rw [hr]; exact m.isLt
    have hl' : introEdge (kept p c.tag m.val false j) ≤ M := by rw [hl]; exact m.isLt.le
    rw [future_agree he hr' K T, past_agree he hl' K T]

include h

private theorem band_clock (e : ℕ → ℕ) (K : ℕ) (T : Label → ℕ → Op) :
    c'.bandProducts e K T = c.bandProducts e K T := by
  cases c
  cases c'
  obtain ⟨ht,hs,hl,_⟩ := h
  dsimp only at ht hs hl
  subst_vars
  rfl

/-- Active coordinate types depend on the residue, so the band tables
on the two layouts are equal in the same type. -/
theorem bandProducts (he : ∀ j < M, e j = e' j) (K : ℕ) (T : Label → ℕ → Op) :
    c'.bandProducts e' K T = c.bandProducts e K T :=
  (band_extras c' he K T).trans (h.band_clock e K T)

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
