module

public import Weights.ClusterForecastSource
public import Weights.ClusterForecastSide

@[expose] public section

/-!
# The parameter estimate inside the actual trial box

The energy and passive discrepancies are supplied by the defining
inequalities of the finite box. The history discrepancy is the sole
inductive hypothesis at the current node.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster Weights.Inverse Real
open Damping.Waits (cutoff)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : Label → Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {H B C J a R α μ E A : ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {S : ℕ → Forecast.Packet.State D r}
    {L : ℕ → support (M+1) → ℝ}

local notation "e" => Fin.last M
local notation "w" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ A J E U K Y Z T

theorem trial_shift
    {κ : (box₀).box → ℕ → Forecast.Packet.Slice D r (support (M+1)) → ℝ}
    (q : g.Trials (fun t : (box₀).box => t.val) κ L H B C)
    (t : (box₀).box) (i : c.Time e)
    (hs : Ready a R α U c.short c.long K) (hα : α ≤ R)
    (htot : total a R U c.long ≤ 1/2) (hr : ∀ j, r j = Damping.Waits.freq R a j.1)
    (hb : g.β = b.β) (ho : b.old = Forecast.oldLabels K M)
    (ht : (∑ j : support (M+1), tolerance (r j.val)) ≤ 1)
    (hE : c.energyAt t.val (c.stamp e i) ≤ H)
    (hm : energyFactor g.β H * (∑ j : support (M+1), tolerance (r j.val)) ≤
      c.margin g.β t.val (c.stamp e i))
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, c.center M ≤ d.index u →
      Z d u = Forecast.Packet.retainedPoint b (S (d.index u - c.center M)) (c.slotLabel d))
    (hT : ∀ v : Fin (c.N+1), c.center M ≤ v.val →
      T v = (S (v.val-c.center M)).energy)
    (hS : ∀ j ∈ b.old, ‖(S (c.stamp e i-c.center M)).z j‖ ≤ cutoff α c.short j.1)
    (hf : Forecast.Packet.shiftCost b.β (2 * H) *
      (∑ j : support (M+1), cutoff α c.short j.val.1) ≤ 1)
    (hh : Forecast.Packet.newMass b (support (M+1)) (S (c.stamp e i-c.center M))
      (g.error t.val (κ t) (c.stamp e i)) ≤ w (c.stamp e i)) :
    dist (Forecast.Packet.view b (S (c.stamp e i-c.center M))) (g.sourceParams t.val (κ t) e i) ≤
      w (c.stamp e i) * (energyCap a A μ + 1) := by
  refine q.new_shift t i _ hs hα hr hb ho ht hE hm (new_level t hT i)
    (hs.delta_le ..) (Forecast.Packet.weight_one hs htot (c.stamp_le e i)) ?_ hS hf hh
  intro j hj
  obtain ⟨hu,hv⟩ := g.new_passive t (κ t) hZ i (j := j) hj
  exact ⟨hu,hv.trans (mul_le_of_le_one_left (hs.weight_pos ..).le
    (sqrt_le_one.mpr (cutoff_le_one hs.toSchedule hs.alpha j.val.1)))⟩

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
