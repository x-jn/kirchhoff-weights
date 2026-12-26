module

public import Unified.Trial

@[expose] public section

/-!
# Nonemptiness of the common box

The long incoming stay makes every external reference small enough
at its own anchor. The previous orbit fixes all older slots without
a change at their anchors.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock
open Cascade Cascade.EdgeTypes Weights.Inverse
open Damping.Waits (cutoff)
open Real

variable {σ : Type} {p M W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α μ A J E : ℝ} {V : ℕ → ℝ} {K : ℕ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {q : Stage.Passive.Constants}

theorem trial_cutoff (u : Stage.Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hy : ∀ i : c.Slot, ‖i.active Y‖ ≤ q.E*i.factor α) (i : c.Slot) :
    ‖i.active Y‖ ≤ cutoff α c.short (c.slotLabel i).1 := by
  have hf := i.factor_le u.damping.toReady.toSchedule u.damping.alpha hS
    (hp i.edge.val).1 le_rfl
  rw [c.label_generation] at hf
  have hs := u.small (c.slotLabel i).1
  have hq : q.E ≤ 2*(q.E+1)*max 1 (Stage.Passive.pastCap q.A q.B q.c) :=
    (show q.E ≤ 2*(q.E+1) by linarith only [q.hE]).trans
      (le_mul_of_one_le_right (by linarith only [q.hE]) (le_max_left _ _))
  have he := (mul_le_mul_of_nonneg_right hq hs.pos.le).trans hs.size
  have ho : 2 ≤ i.order := by
    unfold Stage.Passive.Slot.order
    split <;> norm_num
  refine (hy i).trans ((mul_le_mul_of_nonneg_left hf q.hE).trans ?_)
  have he2 := pow_le_pow_of_le_one hs.pos.le hs.upper ho
  refine (mul_le_mul_of_nonneg_left he2 q.hE).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left hs.pos.le he

theorem trial_nonempty (u : Stage.Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A)
    (hy : ∀ i : c.Slot, ‖i.active Y‖ ≤ q.E*i.factor α)
    (hz : ∀ i j, ‖Z i j‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hold : ∀ i : c.Slot, (c.slotLabel i).1 + K + 3 ≤ M/4 →
      i.active Y = Z i (i.bound c.N))
    (hj : JumpBound c.m (c.trialScale a R α V K) (modelJump c.m I Y) q.J)
    (ht : T 0 = E) :
    (c.trial a R α μ A q.J E V K Y Z T).box.Nonempty := by
  let b := c.trial a R α μ A q.J E V K Y Z T
  have h := u.damping.toReady
  have hs := h.toSchedule
  have hmatch := c.trial_anchor (μ := μ) (A := A) (J := q.J) (E := E) (T := T)
    h u.quarter hz (c.trial_cutoff u hp hS hy) hold
  refine b.nonempty (c.trial_itinerary hs h.alpha) q.hJ hj hz
    (c.trial_shift hs) ?_ ht (c.trial_energy hs hA u.positive)
  intro i
  have hanch : b.Anchored := c.trial_anchored
  rw [hanch.seed_eq i]
  exact hmatch i

end Kirchhoff.Unified.Stage.Restore.Clock
