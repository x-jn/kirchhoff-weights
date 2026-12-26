module

public import Unified.ForecastCenter
public import Unified.StagePassiveReady

@[expose] public section

/-!
# Passive sizes and the two centers at the shared reading

Older coordinates have equal left and right readings. For every
other coordinate the new center at the junction is zero. Retaining
the old value at that one point costs only the recent-label bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Start

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits Finset

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Restore.Clock σ p (M+1))
    {α a R μ D r V η : ℝ} {U : ℕ → ℝ} {K W : ℕ} {q : Passive.Constants}
    {q₀ : Parameter} (g : Start) (X : Label → ℕ → Pair)

def throughMiddle (d : c.Slot) (u : d.Local c.N) : Pair :=
  if 0 < M ∧ d.index u ≤ c.center M then X (c.slotLabel d) (d.index u)
  else g.centerZ c X d u

theorem index_after (d : c.Slot) (u : d.Local c.N) :
    d.index u - c.center M ≤ c.out M + 1 + incoming c.short c.long (M+1) := by
  have hj := d.index_le (c.inner_le d) u
  change d.index u ≤ middle c.short c.long c.out (M+1) at hj
  rw [middle_succ,edgeSteps] at hj
  exact Nat.sub_le_iff_le_add'.mpr hj

theorem centerZ_tail
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r V η (sizes α c.short))
    (hc : Allowed c.short c.long W c.out)
    (d : c.Slot) (u : d.Local c.N) (hj : c.center M ≤ d.index u) :
    ‖g.centerZ c X d u‖ ≤ cutoff α c.short (c.slotLabel d).1 ^ 3 := by
  rw [g.centerZ_after c X d u hj,state]
  by_cases hi : c.slotLabel d ∈ g.b.old
  · exact (norm_le_length _).trans
      (hp.pairs _ (mem_Icc.mpr (hc M)) _ (index_after c d u) _ hi)
  · rw [z,trajectory_new hi,norm_zero]
    exact pow_nonneg (cutoff_pos ..).le _

theorem centerZ_size
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r V η (sizes α c.short))
    (hc : Allowed c.short c.long W c.out)
    (hu : Passive.Uniform q a R α μ U c.short c.long K W)
    (d : c.Slot) (u : d.Local c.N)
    (hx : d.index u < c.center M →
      ‖X (c.slotLabel d) (d.index u)‖ ≤ cutoff α c.short (c.slotLabel d).1) :
    ‖g.centerZ c X d u‖ ≤ cutoff α c.short (c.slotLabel d).1 := by
  rcases lt_or_ge (d.index u) (c.center M) with h | h
  · rw [g.centerZ_before c X d u h]
    exact hx h
  · have hε := (cutoff_pos α c.short (c.slotLabel d).1).le
    have h1 := cutoff_le_one hu.damping.toReady.toSchedule hu.damping.alpha (c.slotLabel d).1
    refine (g.centerZ_tail c X hp hc d u h).trans ?_
    rw [pow_succ,sq]
    exact (mul_le_of_le_one_right (mul_nonneg hε hε) h1).trans (mul_le_of_le_one_right hε h1)

theorem throughMiddle_size
    (hsize : ∀ d : c.Slot, ∀ u : d.Local c.N,
      ‖g.centerZ c X d u‖ ≤ cutoff α c.short (c.slotLabel d).1)
    (d : c.Slot) (u : d.Local c.N)
    (hx : 0 < M → d.index u ≤ c.center M →
      ‖X (c.slotLabel d) (d.index u)‖ ≤ cutoff α c.short (c.slotLabel d).1) :
    ‖g.throughMiddle c X d u‖ ≤ cutoff α c.short (c.slotLabel d).1 := by
  rw [throughMiddle]
  split
  next h => exact hx h.1 h.2
  next => exact hsize d u

theorem throughMiddle_close
    (hu : Passive.Uniform q a R α μ U c.short c.long K W)
    (hb : g.b.old = oldLabels K M)
    (hj : ∀ i ∈ g.b.old, X i (c.center M) = g.t.z i)
    (d : c.Slot) (u : d.Local c.N)
    (hx : 0 < M → d.index u = c.center M →
      ‖X (c.slotLabel d) (c.center M)‖ ≤ cutoff α c.short (c.slotLabel d).1) :
    ‖g.throughMiddle c X d u - g.centerZ c X d u‖ ≤ √(cutoff α c.short (c.slotLabel d).1) *
      weight a R α U c.short c.long c.out K M (d.index u) := by
  have hn : 0 ≤ √(cutoff α c.short (c.slotLabel d).1) *
      weight a R α U c.short c.long c.out K M (d.index u) :=
    mul_nonneg (Real.sqrt_nonneg _) (hu.damping.weight_pos ..).le
  rw [throughMiddle]
  split
  next h =>
    rcases h.2.eq_or_lt with he | he
    · rw [g.centerZ_shared c X d u he]
      split
      next hi =>
        rw [show X (c.slotLabel d) (d.index u) = g.t.z (c.slotLabel d) by
          rw [he,hj _ hi],sub_self,norm_zero]
        exact hn
      next hi =>
        have hi' := hi
        rw [hb,mem_old] at hi'
        have hX := hx h.1 he
        rw [← he] at hX
        exact hu.damping.recent_change (hu.quarter _) (by omega) hX
          (by rw [norm_zero]; exact (cutoff_pos ..).le) c.out _
    · rw [g.centerZ_before c X d u he,sub_self,norm_zero]
      exact hn
  next => rw [sub_self,norm_zero]; exact hn

/-- An old slot has both its anchor and the entire switch strictly
inside the preceding stage. -/
theorem old_anchor (d : c.Slot) (hl : (c.slotLabel d).1 + K + 3 ≤ M/4) :
    d.edge.val + 1 < M ∧ d.inner < c.center M := by
  have h := old_before (K := K) (M := M) (i := c.slotLabel d) (mem_old.mpr hl)
  have he := (Cascade.mem_active_iff ..).mp
    (show c.slotLabel d ∈ Cascade.activeAt d.edge.val from
      Restore.kept_active p c.tag d.edge.val d.future d.pair)
  have ha : d.edge.val + 1 < M := by omega
  exact ⟨ha,(c.stamp_mem d.edge d.time).2.trans_lt (c.strict ha)⟩

theorem center_anchor_old (Y : c.State)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (d : c.Slot) (hl : (c.slotLabel d).1 + K + 3 ≤ M/4)
    (hx : d.active Y = X (c.slotLabel d) d.inner) :
    d.active (g.centerY c Y φ) = g.centerZ c X d (d.bound c.N) := by
  obtain ⟨he,hi⟩ := old_anchor c d hl
  change g.centerY c Y φ d.edge d.time d.pair = _
  rw [g.centerY_old c Y φ (show d.edge.val < M by omega),
    g.centerZ_before c X d _ (by rw [d.index_bound]; exact hi),d.index_bound]
  exact hx

end Kirchhoff.Unified.Forecast.Start
