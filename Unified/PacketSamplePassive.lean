module

public import Unified.PacketSampleRetained
public import Unified.StageSmall

@[expose] public section

/-!
# Passive coordinates on both sides of a common middle

The appropriate slot depends on the retained edge. The model need
agree only for old labels. Smaller recent coordinates can be estimated
from their cutoff even at the last reading of the retained history.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

open Damping.Waits (cutoff)

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

theorem passive_read (e : Fin M) (i : c.Time e) {l : Label} (hl : l ∉ activeAt e.val) :
    g.pointAt z κ l (c.stamp e i) = c.read (c.stamp e i) l z := by
  apply g.pointAt_other z κ (c.stamp_le e i)
  rintro rfl
  exact hl (by rw [omitted,c.mark_stamp]; exact low_mem ..)

theorem passive_pointAt {α : ℝ} (hz : c.Matches z) (hsmall : c.Small α z)
    (e : Fin M) (i : c.Time e) {l : Label} (hl : l ∉ activeAt e.val) :
    ‖g.pointAt z κ l (c.stamp e i)‖ ≤ cutoff α c.short l.1 := by
  by_cases hm : l ∈ support M
  · obtain ⟨d,u,rfl,hu⟩ := c.passive_at e i (Finset.mem_sdiff.mpr ⟨hm,hl⟩)
    rw [g.passive_read z κ e i hl,← hu,c.read_passive hz]
    exact hsmall d u
  rw [g.pointAt_off z κ _ hm,norm_zero]
  exact (cutoff_pos ..).le

end PacketSystem

namespace RetainedClock

variable {σ₀ : Type} {p₀ k : ℕ} [NeZero p₀]
    {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {D₀ : support M → Param} {r₀ : support M → ℝ}
    {ν₀ : ∀ j, Measure (Band (D₀ j) (r₀ j))} [∀ j, IsProbabilityMeasure (ν₀ j)]
    {g : c.PacketSystem D r ν} {κ : ℕ → Packets D r → ℝ}
    {g₀ : c₀.PacketSystem D₀ r₀ ν₀} {κ₀ : ℕ → Packets D₀ r₀ → ℝ}
    {z₀ : c₀.Path} {b R α μ A J E : ℝ} {V : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Weights.Inverse.Energy c.N}

theorem passive_box (h : RetainedClock c₀ c)
    (hr : Ready b R α V c.short c.long k)
    (hq : ∀ j, 2 * cutoff α c.short j ^ ((1:ℝ)/4) ≤ 1)
    (hz : c₀.Matches z₀) (hs : c₀.Small α z₀)
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, d.index u ≤ c.center M →
      (c.slotLabel d).1 + k + 3 ≤ M/4 →
        Z d u = g₀.pointAt z₀ κ₀ (c.slotLabel d) (d.index u))
    (t : (c.trial b R α μ A J E V k Y Z T).box)
    (e : Fin (M+1)) (he : e.val < M) (i : c.Time e)
    (j : support (M+1)) (hj : j ∉ packetActive e) :
    let s := c.stamp e i
    let x := g₀.pointAt z₀ κ₀ j.val s
    let y := g.point t.val κ s j
    ‖x‖ ≤ cutoff α c.short j.val.1 ∧ ‖y‖ ≤ cutoff α c.short j.val.1 ∧
      ‖x-y‖ ≤ c.trialWeight b R α V k s := by
  dsimp only
  have hn := mt mem_packetActive.mpr hj
  have hx := g₀.passive_pointAt z₀ κ₀ hz hs ⟨e.val,he⟩ (h.oldTime e he i) hn
  rw [h.short,h.stamp_oldTime] at hx
  obtain ⟨d,u,hd,hu⟩ := c.passive_at e i (Finset.mem_sdiff.mpr ⟨j.property,hn⟩)
  have hmatch := c.matches_box c.trial_anchored t
  have hy : g.point t.val κ (c.stamp e i) j = t.val.2.1 d u := by
    rw [← g.pointAt_mem,g.passive_read t.val κ e i hn,← hu,← hd,c.read_passive hmatch]
  have hb : ‖g.point t.val κ (c.stamp e i) j‖ ≤ cutoff α c.short j.val.1 := by
    rw [hy,← hd]
    exact t.property.2.2.1.1 d u
  refine ⟨hx,hb,?_⟩
  refine le_trans (b := Real.sqrt (cutoff α c.short j.val.1) *
      c.trialWeight b R α V k (c.stamp e i)) ?_
    (mul_le_of_le_one_left (hr.weight_pos ..).le (Real.sqrt_le_one.mpr
      (cutoff_le_one hr.toSchedule hr.alpha _)))
  by_cases hl : j.val.1 + k + 3 ≤ M/4
  · have hd' := hZ d u (hu.trans_le ((c.stamp_mem e i).2.trans (c.strict.monotone he)))
      (by rwa [hd])
    rw [hd,hu] at hd'
    rw [← hd',hy,norm_sub_rev,← hd,← hu]
    exact t.property.2.2.1.2.1 d u
  exact hr.recent_change (hq _) (by omega) hx hb c.out _

end RetainedClock
end Kirchhoff.Unified.Stage.Restore.Clock
