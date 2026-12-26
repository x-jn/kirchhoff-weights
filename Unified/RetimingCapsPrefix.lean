module

public import Unified.StageHistory
public import Unified.InverseBandsClock

@[expose] public section

/-!
# Passive sizes on the preceding clock

An old slot can be read through its own local index, including its
active endpoint. A past slot introduced at the very last mark is
strictly passive throughout the preceding open prefix. The zero
extension covers labels absent from that prefix.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E d T : ℝ} {ω δ : Label → ℝ}

theorem prior_slot_size (y : c.before.Shot a R β α μ E d T ω δ)
    (b : c.Slot) (u : b.Local c.N) (hs : b.index u < c.center M) :
    ‖c.before.state β y.ε y.z (b.index u) (c.slotLabel b)‖ ≤
      cutoff α c.short (c.slotLabel b).1 := by
  by_cases hi : b.markIndex < M
  · let b₀ : c.before.Slot := b.predecessor hi
    have hinner : b₀.inner = b.inner := (c.before.slot_inner b₀).trans (c.slot_inner b).symm
    obtain ⟨v,hv⟩ := b₀.index_surjective (show b.index u ≤ c.before.N from hs.le)
      (by rw [hinner]; exact b.index_mem u)
    have hv' := c.before.state_passive β y.ε y.equations.agrees b₀ v
    rw [hv] at hv'
    exact (congrArg norm hv').le.trans (y.small b₀ v)
  cases hb : b.future with
  | true =>
    have hm : M ≤ b.edge.val+1 := by
      simp only [Passive.Slot.markIndex,hb,ite_true,not_lt] at hi
      exact hi
    have hinner : c.center M ≤ b.inner := by
      rw [c.slot_inner,hb]
      exact c.strict.monotone hm
    exact False.elim (hs.not_ge (hinner.trans (c.index_future b hb u)))
  | false =>
    have ha : c.slotLabel b ∉ activeAt (c.owner (b.index u)) := by
      intro h
      have h₀ := (mem_active_iff ..).mp h
      rw [(c.slotLabel_intro b hb).2] at h₀
      have h₁ := c.strict.lt_iff_lt.mp ((c.owner_mem _).1.trans_lt hs)
      simp only [Passive.Slot.markIndex,hb,Bool.false_eq_true,ite_false] at hi
      exact hi (h₀.1.trans_lt h₁)
    rw [← previous_initial y hs]
    exact previous_size y hs ha

end Kirchhoff.Unified.Stage.Restore.Clock
