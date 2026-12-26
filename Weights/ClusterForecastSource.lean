module

public import Weights.ClusterForecastShift
public import Weights.ClusterForecastBudget
public import Weights.ClusterReading
public import Unified.PacketSampleSource

@[expose] public section

/-!
# The parameter shift on the new edge

Only the weak history estimate enters. This permits use inside
the induction proving the stronger weighted estimate. The statement
also covers the terminal section with no outgoing trajectory.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster Forecast
open Damping.Waits (cutoff one_le_freq)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : Label → Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {H B C J a R α W : ℝ} {U : ℕ → ℝ}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Forecast.Packet.Slice D r (support (M+1)) → ℝ}
    {L : ℕ → support (M+1) → ℝ}
    (q : g.Trials z κ L H B C) (x : X)

local notation "e" => Fin.last M

include q in
theorem new_shift (i : c.Time e) (s : Forecast.Packet.State D r)
    (hs : Ready a R α U c.short c.long K) (hα : α ≤ R)
    (hr : ∀ j, r j = Damping.Waits.freq R a j.1)
    (hb : g.β = b.β) (ho : b.old = oldLabels K M)
    (ht : (∑ j : support (M+1), tolerance (r j.val)) ≤ 1)
    (hE : c.energyAt (z x) (c.stamp e i) ≤ H)
    (hm : energyFactor g.β H * (∑ j : support (M+1), tolerance (r j.val)) ≤
      c.margin g.β (z x) (c.stamp e i))
    (hJ : |c.energyAt (z x) (c.stamp e i) - s.energy| ≤ J * W)
    (hw : delta α c.short K M ≤ W) (hw' : W ≤ 1)
    (hp : ∀ j : support (M+1), j.val ∉ activeAt M →
      ‖g.point (z x) (κ x) (c.stamp e i) j‖ ≤ cutoff α c.short j.val.1 ∧
      ‖g.point (z x) (κ x) (c.stamp e i) j - Forecast.Packet.retainedPoint b s j.val‖ ≤ W)
    (hZ : ∀ j ∈ b.old, ‖s.z j‖ ≤ cutoff α c.short j.1)
    (hf : Forecast.Packet.shiftCost b.β (2 * H) * (∑ j : support (M+1), cutoff α c.short j.val.1) ≤ 1)
    (hh : Forecast.Packet.newMass b (support (M+1)) s
      (g.error (z x) (κ x) (c.stamp e i)) ≤ W) :
    dist (Forecast.Packet.view b s) (g.sourceParams (z x) (κ x) e i) ≤ W * (J + 1) := by
  have h₀ := c.stamp_le e i
  have ha := q.reading_energy x h₀ ht hE hm
  have hc := q.reading_bound x h₀ ht hE hm
  have hW := (delta_pos ..).le.trans hw
  have hI : b.old ⊆ support (M+1) := by
    rw [ho]
    intro j hj
    have hi := (Finset.mem_sdiff.mp (old_passive K M hj)).1
    exact mem_support.mpr ((mem_support.mp hi).trans (Nat.lt_succ_self _))
  have hA (j : support (M+1)) (hj : j ∈ packetActive e) : j.val ∉ oldLabels K M :=
    Finset.disjoint_left.mp (old_disjoint K M) (mem_packetActive.mp hj)
  have he (j : Label) : cutoff α c.short j.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(cutoff_pos ..).le,cutoff_le_one hs.toSchedule hs.alpha j.1⟩
  have hT (j : support (M+1)) :
      ‖g.error (z x) (κ x) (c.stamp e i) j‖ ≤ tolerance (Damping.Waits.freq R a j.val.1) := by
    rw [← hr]
    exact q.inside x _ h₀ j
  have hu (j : Label) (_ : j ∈ support (M+1)) : 1 ≤ r j := by
    rw [hr]
    exact one_le_freq hs.scale hs.growth.le _
  have hH := ((q.window x).profile 0 g.start).pos
  rw [sourceParams,hb]
  rw [hb] at ha
  refine Forecast.Packet.view_shift (ε := fun l : Label => cutoff α c.short l.1) hI (fun j hj => by rw [ho]; exact hA j hj)
    (fun j _ => he j) ?_ hZ (show 0 ≤ 2*H by positivity) ?_ ?_ hW hw' ?_ ?_ hf
  · intro j
    exact (hT j).trans ((Forecast.Packet.tolerance_square hs hα _).trans
      (by rw [sq]; exact mul_le_of_le_one_right (he j.val).1 (he j.val).2))
  · intro j hj
    exact ⟨hc j,(hT j).trans (Forecast.Packet.active_tube hs hα (hA j hj) hw)⟩
  · intro j hj
    exact hp j (fun h => hj (mem_packetActive.mpr h))
  · intro j
    exact (Finset.single_le_sum
      (f := fun k : support (M+1) => ‖g.error (z x) (κ x) (c.stamp e i) k -
        Forecast.Packet.retainedError b s k.val‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans ((Forecast.Packet.unweighted hu _ _ _).trans hh)
  · rw [ha]
    exact hJ

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
