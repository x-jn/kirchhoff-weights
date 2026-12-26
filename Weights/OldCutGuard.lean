module

public import Weights.OldCutFlight

@[expose] public section

/-!
# Uniform transverse hits along the physical cut

The lower bounds on retained time and entry velocity are measured
before the passive equation is introduced. The central flight changes
the receiving coordinate.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {x : ℤ →ᵇ Coords r} {n : ℤ} {D δ : ℝ}

structure Transverse (x : ℝ → State ι) (r k : ι) (D δ t : ℝ) : Prop where
  entry : 2*δ ≤ (x 0).2 r
  left : δ ≤ t-δ
  right : t+δ ≤ D
  zero : (x t).1 k = 0
  speed : ∀ s ∈ Icc (t-δ) (t+δ), δ ≤ (x s).2 k
  unique : ∀ s ∈ Icc (t-δ) (t+δ), (x s).1 k = 0 → s = t

theorem transverse_branch {a : Branch r k} {w : Params r}
    (h : Cut.Guard a w D δ δ δ) (hδ : 0 < δ) :
    Transverse (arc w) r k D δ (a.time w) := by
  have ht := sub_le_self (a.time w) hδ.le
  have hs := le_add_of_nonneg_right hδ.le (a := a.time w)
  refine ⟨?_, (h.duration (left_mem_Icc.mpr (ht.trans hs))).1,
    (h.duration (right_mem_Icc.mpr (ht.trans hs))).2,a.height_zero h.safe.source,?_,?_⟩
  · simp only [arc,flow_zero,start,lift,restore]
    exact (Real.sqrt_sq (by positivity : 0 ≤ 2*δ)).symm.trans_le
      (Real.sqrt_le_sqrt h.safe.margin)
  · intro s hs
    exact h.speed.trans (a.speed_lt _ h.safe.source _ (h.safe.window hs)).le
  · intro s hs hz
    exact ((a.unique _ h.safe.source _ (h.safe.window hs)).mp hz).symm


theorem transverse_cut (h : b.Windows p x D δ δ δ δ) (hδ : 0 < δ) (n : ℤ) :
    Transverse (cutFlow b p x n) (omitted r k n) (omitted r k (n+1)) D δ
      (cutTime b p x n) := by
  unfold cutFlow cutTime omitted cutState
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · simp only [Cut.tag_left hn,ite_eq_right (by omega : ¬0 < n),ite_eq_right (by omega : ¬0 < n+1)]
    exact transverse_branch (h.left n hn (x n) (by simpa using hδ.le)) hδ
  · exact transverse_branch (h.middle (x 0) (by simpa using hδ.le)) hδ
  · simp only [Cut.tag_right hn,ite_eq_left hn,ite_eq_left (by omega : 0 < n+1)]
    exact transverse_branch (h.right n hn (x n) (by simpa using hδ.le)) hδ

end Kirchhoff.Weights.Old
