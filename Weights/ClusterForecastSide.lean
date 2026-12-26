module

public import Unified.RestoreInput
public import Unified.RestoreRoles
public import Unified.PacketSampleSource
public import Unified.TrialBridge
public import Weights.ClusterForecastInitial

@[expose] public section

/-!
# Reading a packet trial on the passive side of the added edge

This includes the overlapping middle and the last node. An old
label at the middle is assigned its incoming value. A recent one
has the zero outgoing model instead.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade MeasureTheory Weights.Cluster Weights.Inverse Real
open Damping.Waits (cutoff)

variable {σ : Type} {p M : ℕ} [NeZero p]

section
variable {c : Clock σ p M} {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) {z : c.Path} (κ : ℕ → Packets D r → ℝ)

theorem passive_point (hz : c.Matches z) (e : Fin M) (i : c.Time e)
    {j : support M} (hj : j.val ∉ activeAt e.val) :
    ∃ (d : c.Slot) (u : d.Local c.N), c.slotLabel d = j.val ∧
      d.index u = c.stamp e i ∧ g.point z κ (c.stamp e i) j = z.2.1 d u := by
  obtain ⟨d,u,he,ht⟩ := c.passive_at e i (Finset.mem_sdiff.mpr ⟨j.property,hj⟩)
  refine ⟨d,u,he,ht,?_⟩
  have hn : j ≠ c.marked g.start (c.stamp e i) := by
    intro h
    apply hj
    rw [h,c.marked_val g.start (c.stamp_le e i)]
    exact (c.inputAxis e i).property
  rw [g.point_other z κ _ _ hn,← ht,← he,c.read_passive hz]

theorem passive_small {α : ℝ} (hz : c.Matches z) (hs : c.Small α z)
    (e : Fin M) (i : c.Time e) {j : support M} (hj : j.val ∉ activeAt e.val) :
    ‖g.point z κ (c.stamp e i) j‖ ≤ cutoff α c.short j.val.1 := by
  obtain ⟨d,u,he,_,hy⟩ := g.passive_point κ hz e i hj
  rw [hy,← he]
  exact hs d u

end

variable {c : Clock σ p (M+1)} {a R α μ A J E : ℝ}
    {K : ℕ} {U : ℕ → ℝ} {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {D : Label → Param} {r : Label → ℝ} {b : Forecast.Packet.Scale D r}
    {S : ℕ → Forecast.Packet.State D r}
    (g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val))
    (t : (c.trial a R α μ A J E U K Y Z T).box)
    (κ : ℕ → Forecast.Packet.Slice D r (support (M+1)) → ℝ)

local notation "e" => Fin.last M
local notation "w" => c.trialWeight a R α U K

theorem new_passive
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, c.center M ≤ d.index u →
      Z d u = Forecast.Packet.retainedPoint b (S (d.index u - c.center M)) (c.slotLabel d))
    (i : c.Time e) {j : support (M+1)} (hj : j.val ∉ activeAt M) :
    ‖g.point t.val κ (c.stamp e i) j‖ ≤ cutoff α c.short j.val.1 ∧
      ‖g.point t.val κ (c.stamp e i) j - Forecast.Packet.retainedPoint b
        (S (c.stamp e i - c.center M)) j.val‖ ≤
        √(cutoff α c.short j.val.1) * w (c.stamp e i) := by
  obtain ⟨d,u,he,ht,hy⟩ := g.passive_point κ
    (c.matches_box c.trial_anchored t) e i (j := j) hj
  have h₀ : c.center M ≤ d.index u := ht.symm ▸ (c.stamp_mem e i).1
  rw [hy,← he,← ht,← hZ _ _ h₀]
  exact ⟨t.property.2.2.1.1 d u,t.property.2.2.1.2.1 d u⟩

theorem new_level
    (hT : ∀ v : Fin (c.N+1), c.center M ≤ v.val →
      T v = (S (v.val-c.center M)).energy)
    (i : c.Time e) :
    |c.energyAt t.val (c.stamp e i) - (S (c.stamp e i-c.center M)).energy| ≤
      energyCap a A μ * w (c.stamp e i) := by
  let v : Fin (c.N+1) := ⟨_,Nat.lt_succ_of_le (c.stamp_le e i)⟩
  have hv := t.property.2.2.2.1 v
  change ‖t.val.2.2 v - T v‖ ≤ energyCap a A μ * w (c.stamp e i) at hv
  rw [hT v (c.stamp_mem e i).1,Real.norm_eq_abs] at hv
  rw [c.energyAt_eq _ (c.stamp_le e i)]
  exact hv

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
