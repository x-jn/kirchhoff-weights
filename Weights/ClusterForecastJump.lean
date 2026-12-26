module

public import Weights.ClusterForecastSide
public import Weights.ClusterForecastTerminal
public import Weights.ClusterForecastBudget
public import Unified.PacketSampleRetained
public import Damping.SpectralOldTerminal

@[expose] public section

/-!
# Jump from a matched old terminal to the next forecast

The estimate concerns two different readings of the same middle.
No estimate for the discrepancy of neighboring charts is required.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster Forecast
open Cascade.UniformInverse (last)
open Damping.Waits (cutoff)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p M}
    {D : Label → Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {H B C a R α : ℝ} {U : ℕ → ℝ}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Forecast.Packet.Slice D r (support M) → ℝ}
    {L : ℕ → support M → ℝ}
    (q : g.Trials z κ L H B C) (x : X)

local notation "s₀" => Forecast.Packet.initial b (support M)
  (g.arc (z x) (κ x) c.N 0) (c.energyAt (z x) c.N)

include q in
theorem model_jump
    (h : (c.packetPath (z x) (κ x)).Agreement g.elastic g.damping g.time
      (c.marked g.start) g.θ c.N)
    (hz : c.Matches (z x)) (hx : c.Small α (z x))
    (hs : Ready a R α U c.short c.long K) (hα : α ≤ R)
    (hr : ∀ j, r j = Damping.Waits.freq R a j.1)
    (hb : g.β = b.β) (ho : b.old = oldLabels K M)
    (hZ : ∀ j ∈ b.old, ‖(s₀).z j‖ ≤ cutoff α c.short j.1)
    (hf : Forecast.Packet.shiftCost b.β (2 * H) * (∑ j : support M, cutoff α c.short j.val.1) ≤ 1) :
    dist (g.edgeReading (z x) (κ x) (M-1) c.N) (Forecast.Packet.view b s₀) ≤
      delta α c.short K M := by
  have hM : 0 < M := by
    by_contra! hn
    have hp := g.start
    change 0 < c.center M at hp
    have hh : c.center M = c.center 0 := congrArg c.center (Nat.eq_zero_of_le_zero hn)
    rw [hh,c.center_zero] at hp
    exact lt_irrefl _ hp
  let e : Fin M := ⟨M-1,by omega⟩
  let i : c.Time e := last _ _
  have hi : c.stamp e i = c.N := by
    unfold i
    rw [c.stamp_last,show e.val + 1 = M by dsimp [e]; omega]
  have hI : b.old ⊆ support M := by
    rw [ho]
    exact fun _ hj => (Finset.mem_sdiff.mp (old_passive K M hj)).1
  have hA (j : support M) (hj : j ∈ retained M (activeAt (M-1))) :
      j.val ∉ b.old := by
    rw [ho]
    exact fun h₀ => (Finset.mem_sdiff.mp (old_passive K M h₀)).2 ((mem_retained j).mp hj)
  have hae : g.arc (z x) (κ x) c.N 0 =
      assemble (g.point (z x) (κ x) c.N) (g.error (z x) (κ x) c.N) :=
    (c.packetPath (z x) (κ x)).trajectory_initial g.elastic g.damping g.time
      (c.marked g.start) g.θ c.N
  have he : energy (fun j : support M => b.ν j.val) g.β
      (g.point (z x) (κ x) c.N) (g.error (z x) (κ x) c.N) = c.energyAt (z x) c.N := by
    rw [← energy_assemble,← hae]
    exact h.node_energy c.N le_rfl
  have hc : ∀ j : support M,
      g.error (z x) (κ x) c.N j (centre D r j.val) = 0 := by
    intro j
    rw [error,Candidate.errors_eq]
    exact reconstructed_centre ..
  have hH := ((q.window x).profile 0 g.start).pos
  rw [dist_comm,edgeReading,hb,hae]
  rw [hae] at hZ
  rw [hb] at he
  refine Forecast.Packet.view_jump (ε := fun l : Label => cutoff α c.short l.1) hI hA
    (fun j _ => ⟨(cutoff_pos ..).le,cutoff_le_one hs.toSchedule hs.alpha j.1⟩) ?_ hc
    (show 0 ≤ 2*H by positivity) (fun j _ => q.terminal_central x h le_rfl j)
    ?_ hZ (delta_pos ..).le (Forecast.Packet.delta_one hs M) ?_ he hf
  · intro j
    refine (q.inside x c.N le_rfl j).trans ?_
    rw [hr]
    exact Forecast.Packet.tolerance_square hs hα _
  · intro j hj
    have hp := g.passive_small (κ x) hz hx e i
      (j := j) (fun hu => hj ((mem_retained j).mpr hu))
    rw [hi] at hp
    exact hp
  intro j _ hj
  rw [ho] at hj
  exact Forecast.Packet.recent_cutoff hs hj

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
