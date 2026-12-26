module

public import Unified.PacketArcTrial
public import Unified.StageNewInput

@[expose] public section

/-!
# The active coordinates of the last edge inside the packet trial

The retained chart entries are unchanged by restoration, even when
the corresponding spectral laws have no atom at their marked points.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.EdgeTypes Cascade.Directions Weights.Cluster Weights.Inverse

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν)
    {J a R α μ E A b : ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}

local notation "e" => Fin.last M
local notation "w" => c.trialWeight a R α U K

theorem trial_chart
    (t : (c.trial a R α μ A J E U K Y Z T).box)
    (κ : ℕ → Packets D r → ℝ) (i : c.Time e)
    (hs : Ready a R α U c.short c.long K) (hJ : 0 ≤ J)
    {y u : Label → ℝ → ℝ}
    (hy : ∀ k : c.Axis e, ‖Y e i k - (y (c.label e i k) 0,u (c.label e i k) 0)‖ ≤ b)
    {l : Label} (hl : l ∈ activeAt M) (hn : l ≠ c.omitted (c.stamp e i)) :
    let X := g.arc t.val κ (c.stamp e i)
    Damping.Arcs.deviation (byLabel (position X)) (byLabel (Weights.Cluster.velocity X)) y u l ≤
      J * w (c.stamp e i) + b := by
  obtain ⟨k,rfl⟩ := c.label_covers e i hl hn
  let j : support (M+1) := ⟨_,c.label_mem e i k⟩
  let X := g.arc t.val κ (c.stamp e i)
  change ‖(byLabel (position X) j.val 0,byLabel (Weights.Cluster.velocity X) j.val 0) -
    (y j.val 0,u j.val 0)‖ ≤ _
  rw [byLabel_apply,byLabel_apply,position,Weights.Cluster.velocity,Prod.mk.eta]
  have hx : central (X 0) j = t.val.1 e i k := by
    unfold X
    rw [g.initialPoint]
    exact g.point_active t.val κ (c.matches_box c.trial_anchored t) e i k j.property
  rw [hx,mul_comm J]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y e i k) _).trans (add_le_add ?_ (hy k))
  have ht := t.property.1 e i k
  change ‖t.val.1 e i k - Y e i k‖ ≤
    width c.m I α (c.trialScale a R α U K) e i.val k * J at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hs.weight_pos ..).le
      (Cascade.UniformInverse.Profile.weight_le hs.alpha.le _ _ _)) hJ)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
