module

public import Unified.PacketInverseStep
public import Unified.RetimingClock

@[expose] public section

/-!
# Old packet trials at the same label

The previous table and the trial table are both tested at the centre.
The bounds for a fast or slow label are obtained from the same
coefficient and duration comparisons on that chronological step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Set Damping.Arcs
open Damping.Waits (nodeGen)
open Weights.Cluster (Band Param Packets)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α β H L J E I : ℝ}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {c₀ : Clock σ p M}
    {D₀ : support M → Param} {r₀ : support M → ℝ}
    {ν₀ : ∀ j, Measure (Band (D₀ j) (r₀ j))} [∀ j, IsProbabilityMeasure (ν₀ j)]
    {g₀ : c₀.PacketSystem D₀ r₀ ν₀}
    {z₀ : c₀.Path} {κ₀ : ℕ → Packets D₀ r₀ → ℝ}
    {B C : ℝ} {L₁ : ℕ → support (M+1) → ℝ}
    {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {stop : X → ℕ → Packets D r → ℝ}

theorem Trials.changes (h : g.Trials f stop L₁ H B C) (x : X)
    (hc : Retiming c₀ c.previous)
    (hw : Schedule a R V c.short c.long) (hL : 0 ≤ L)
    (hfreq : ∀ i : Label, Passive.Test a R β (γ (ω i)) (ω i) L i.1)
    (hg : Passive.Gains a L q.F q.C J E K) (hI : 0 ≤ I)
    (hcost : max 1 (Passive.packetCost H g.T) * I ≤ L * q.F)
    (hb : g.β = β) (hb₀ : g₀.β = β) (hT : g₀.T = g.T)
    (hold : ∀ j < c.center M, Control (Damping.Arcs.ceiling H) g₀.T (g₀.phaseField z₀ κ₀ j))
    (hd : ∀ j < c.center M, |g₀.phaseTime z₀ κ₀ j - g.phaseTime (f x) (stop x) j| ≤
      I * c.trialWeight a R α V K j)
    (he : ∀ j < c.center M, ∀ t ∈ Icc 0 g.T,
      |g₀.phaseField z₀ κ₀ j t - g.phaseField (f x) (stop x) j t| ≤
        I * c.trialWeight a R α V K j) :
    c.PacketChanges q a R α V K
      (g.phaseTrace β γ ω (f x) (stop x)) (g₀.phaseTrace β γ ω z₀ κ₀)
      (g.external a R β γ ω (f x) (stop x)) (g₀.external a R β γ ω z₀ κ₀) := by
  intro i _ j hj
  have hs : j < c.N := hj.trans_le (c.strict.monotone (Nat.le_succ M))
  have hj₀ : j < c₀.N := hj.trans_eq hc.N
  have ht := hfreq i
  have hh := h.phase_tilt x hs ht.shear (ht.tilt.trans_eq hb.symm)
  have hh₀ := (hold j hj).tilt ht.shear
    (fun _ hu => (ht.tilt.trans_eq hb₀.symm).trans (g₀.phase_base z₀ κ₀ j hu))
  have hm₀ := g₀.phaseTime_mem z₀ κ₀ j
  rw [hT] at hh₀ hm₀
  have htime := (abs_sub_comm ..).trans_le (hd j hj)
  refine Passive.PacketStep.of_bound hw ht hL hg (hw.weight_pos ..).le q.hF hI hcost htime ?_
  rw [g.external_apply a R β γ ω _ _ i hs,g₀.external_apply a R β γ ω _ _ i hj₀]
  have hgen : nodeGen c.short c.long c.out j = nodeGen c₀.short c₀.long c₀.out j :=
    hc.generation hj₀.le
  rw [← hgen]
  exact Passive.packet_difference hh hh₀ (g.phaseField_continuous _ _ j)
    (g₀.phaseField_continuous _ _ j) (g.phaseTime_mem _ _ j) hm₀ htime
    (fun t hu => (abs_sub_comm ..).trans_le (he j hj t hu)) _

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
