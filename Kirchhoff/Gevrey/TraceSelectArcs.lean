module

public import Kirchhoff.Gevrey.FixedArcsClipping

@[expose] public section

/-!
# Keeping the transfer when removing the clipping floor

The data and the local clocks in the final matched table coincide with
those of the selected fixed point. The correction operators may be chosen
after selection. All modes, including the restored one, then evolve by
the same transfer as in the comparison problem.

Adapted from Jianuo Xu, `Cascade/Gluing` and `Cascade/MatchedTable`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Gluing Set

variable {N : ℕ} {w : ℕ → ℕ} {β E r a η l u : ℝ} {e : Label ↪ ℕ} {H : ℕ → ℝ}
  {A : ArcTable N w}

variable {D : Data N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {c : Table N w Pair → Table N w Pair} {x : Table N w Pair}

theorem exists_fixed_fits_same (hN : 0 < N) (hx : x ∈ D.box) (hr : D.R = fixedRadius η H)
    (hm : Matches c (fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time) x)
    (hc : ∀ s t, Step s t → FixedStepControl β E l u (fun i => freq (e i.val))
      (fun j => r * a^j) x (c x) s t (time x s)) :
    ∃ C : Node N w → Correction (Mode N),
      (⟨D,x,time x,C⟩ : ArcTable N w).FixedFits e r a η H l u β E := by
  have hs (s : Node N w) : ∃ B : Correction (Mode N), ∀ t, Step s t →
      Matched β (rates (fun i => freq (e i.val)) (fun j => r * a^j) s)
        (fixedInput β E x s) (time x s) (markMode s) (markMode t) (x s) (x t) B := by
    by_cases h : ∃ t, Step s t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨B, ha, hlin, hfix⟩ := (hc s t ht).correction
      refine ⟨B, fun t' ht' => ?_⟩
      obtain rfl := (step_unique ht ht' rfl).2
      exact matched_of_fixedTransfer hm ht ha (hc _ _ ht).crossing hlin hfix
    · exact ⟨⟨∅, 0, 0, 0, 0⟩, fun t ht => (h ⟨t, ht⟩).elim⟩
  choose B hB using hs
  refine ⟨B, FixedFits.of_steps hx hr (fun s t h => (hc s t h).duration) ?_ hB⟩
  have hk : 0 < Trial.offset w (4*N) := by
    simpa using offset_strictMono w (show 0 < 4*N by omega)
  obtain ⟨s, t, hs, he⟩ := step_at (w := w) (N := N) hk
  change 0 < margin β E 0 0 (markedAt N w 0) (descend x 0)
  rw [← he, markedAt_stamp, Data.descend_eq hx]
  exact (hc s t hs).positive

namespace FixedFits

/-- The forward step transports restored states, including any
coordinate which was omitted on either of these sections. -/
theorem transfer_state (h : A.FixedFits e r a η H l u β E) (hτ : A.τ = time A.x)
    (i : Mode N) {k : ℕ} (hk : k < Trial.offset w (4*N)) :
    let P := A.fixedPlan e r a
    fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time A.x k i
      (slot (P.state β E k) i) = slot (P.state β E (k+1)) i := by
  dsimp only
  have h₁ := ((A.fixedPlan e r a).assemble h.initial_margin h.matched
    (Nat.succ_le_of_lt hk)).2
  rw [← h₁, Schedule.time_succ, (A.fixedPlan e r a).all_arcs h.initial_margin h.matched hk]
  obtain ⟨s,t,hs,rfl⟩ := step_at (w := w) (N := N) hk
  have hd : (A.fixedPlan e r a).duration (stamp s) = A.τ s :=
    schedule_duration (fun i => freq (e i.val)) A.x (fun j => r * a^j) A.τ A.C hs
  rw [fixedTransfer_step _ _ _ _ _ _ hs, fixedPlan_state h.box, fixedPlan_arc h.box _ _ hs, hd, hτ,
    transferEquiv_apply, transfer_push]
  rfl

/-- Both directions of propagation hold on the entire matched table. -/
theorem move_state (h : A.FixedFits e r a η H l u β E) (hτ : A.τ = time A.x)
    (i : Mode N) {s t : ℕ} (hs : s ≤ Trial.offset w (4*N)) (ht : t ≤ Trial.offset w (4*N)) :
    let P := A.fixedPlan e r a
    move (fun k => fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time A.x k i)
      s t (slot (P.state β E s) i) = slot (P.state β E t) i := by
  let T := fun k => fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time A.x k i
  let z := fun k => slot ((A.fixedPlan e r a).state β E k) i
  have hh (k : ℕ) (hk : k ≤ Trial.offset w (4*N)) : move T 0 k (z 0) = z k := by
    induction k with
    | zero => exact move_self _ _ _
    | succ k ih =>
      rw [move_succ, ih (Nat.le_of_succ_le hk)]
      exact h.transfer_state hτ i hk
  change move T s t (z s) = z t
  rw [← hh s hs, move_cancel]
  exact hh t ht

end FixedFits

#print axioms exists_fixed_fits_same
#print axioms FixedFits.move_state

end Kirchhoff.Cascade.Trial.ArcTable
