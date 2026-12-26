module

public import Unified.PacketLossInitial
public import Unified.PacketSampleArc
public import Weights.ClusterForecastTrial

@[expose] public section

/-!
# Complete initial bounds from the box and retained forecast

The same statement at the common middle uses the outgoing active set
and the passive readings furnished by the trial's matching equations.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label activeAt)
open Weights.Cluster (Pair Param Candidate assemble central tolerance)
open Forecast.Packet (Scale State Slice newMass retainedPoint)
open Damping.Waits (cutoff)
open Restore

variable {σ : Label → Param} {r : Label → ℝ} {M : ℕ}
structure Initial (b : Scale σ r) (s : State σ r)
    (z : ℝ → Field σ r (support (M+1))) (x : support (M+1) → Pair)
    (h : Field σ r (support (M+1))) (α B w : ℝ) (S : ℕ → ℝ) : Prop where
  zero : z 0 = assemble x h
  central_zero : ∀ i, central (z 0) i = x i
  active : ∀ i : support (M+1), i.val ∈ activeAt M → ‖x i‖ ≤ B - 1
  passive : ∀ i : support (M+1), i.val ∉ activeAt M → ‖x i‖ ≤ cutoff α S i.val.1
  deviation : ∀ i, ‖h i‖ ≤ tolerance (r i.val)
  forecast : ∀ i ∈ b.old, ∀ u, ‖s.z i u‖ ≤ cutoff α S i.1
  shift : ∀ i : support (M+1), i.val ∈ b.old →
    ‖x i - central s.z i.val‖ ≤ √(cutoff α S i.val.1) * w
  mass : newMass b (support (M+1)) s h ≤ w


variable {p K : ℕ} [NeZero p] {τ : Type} {c : Clock τ p (M+1)}
    {b : Scale σ r}
    {g : c.PacketSystem (fun j => σ j.val) (fun j => r j.val) (law b (support (M+1)))}
    {H B C J a R α μ E A B₀ : ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Weights.Inverse.Energy c.N}
    {S : ℕ → State σ r} {L : ℕ → support (M+1) → ℝ}

local notation "e" => Fin.last M
local notation "W" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ A J E U K Y Z T

theorem trial_entry
    {k : (box₀).box → ℕ → Slice σ r (support (M+1)) → ℝ}
    (q : g.Trials (fun t : (box₀).box => t.val) k L H B C)
    (t : (box₀).box) (i : c.Time e)
    (hi : c.stamp e i < c.N) (hB : 2*H+4 ≤ B₀)
    (ho : b.old = Forecast.oldLabels K M)
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, c.center M ≤ d.index u →
      Z d u = retainedPoint b (S (d.index u - c.center M)) (c.slotLabel d))
    (hS : ∀ j ∈ b.old, ‖(S (c.stamp e i-c.center M)).z j‖ ≤ cutoff α c.short j.1)
    (hh : newMass b (support (M+1)) (S (c.stamp e i-c.center M))
      (g.error t.val (k t) (c.stamp e i)) ≤ W (c.stamp e i)) :
    Initial b (S (c.stamp e i-c.center M)) (g.arc t.val (k t) (c.stamp e i))
      (g.point t.val (k t) (c.stamp e i)) (g.error t.val (k t) (c.stamp e i))
      α B₀ (W (c.stamp e i)) c.short := by
  let u := c.packetPath t.val (k t)
  have hp := u.central_initial g.elastic g.damping g.time (c.marked g.start) g.θ (c.stamp e i)
  refine ⟨u.trajectory_initial g.elastic g.damping g.time (c.marked g.start) g.θ _,
    fun i => congrFun hp i,?_,?_,q.inside t _ hi.le,?_,?_,hh⟩
  · intro j _
    exact (q.point_size t hi j).trans (by linarith only [hB])
  · intro j hj
    exact (g.new_passive t (k t) hZ i (j := j) hj).1
  · intro j hj u
    exact (ContinuousMap.norm_coe_le_norm _ u).trans (hS j hj)
  intro j hj
  have hA : j.val ∉ activeAt M := by
    rw [ho] at hj
    exact fun hu => Finset.disjoint_left.mp (Forecast.old_disjoint K M) hu hj
  have h := (g.new_passive t (k t) hZ i (j := j) hA).2
  rwa [retainedPoint,ite_eq_left hj] at h

end Kirchhoff.Unified.Stage.PacketLoss
