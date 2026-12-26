module

public import Damping.SpectralTrialControl
public import Weights.ClusterTrialCompare
public import Unified.PacketLossInputs
public import Unified.StageLossOverlap

@[expose] public section

/-!
# The physical inputs at a stopped packet trial
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label activeAt)
open Weights.Cluster (Param Pair phase Candidate assemble central tolerance)
open Forecast.Packet (Scale State)
open Restore

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {τ : Type} {n M : ℕ} [NeZero n] {c : Clock τ n M}
    {g : c.PacketSystem (fun i => σ i.val) (fun i => r i.val) (law b (support M))}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {k : X → ℕ → Field σ r (support M) → ℝ} {L : ℕ → support M → ℝ}
    {H B C Z : ℝ} {i : ℕ}

theorem trial_window (q : g.Trials z k L H B C) (x : X) (hi : i < c.N)
    (hb : b.β = g.β) (hr : b.ρ = g.ρ i) (hu : Damping.Arcs.ceiling H ≤ Z)
    (ht : g.T ≤ Z) :
    Window b (g.arc (z x) (k x) i) (g.phaseTime (z x) (k x) i) Z := by
  have h := (q.window x).profile i hi
  have ha := (c.packetPath (z x) (k x)).trajectory_solves g.elastic g.damping g.time
    (c.marked g.start) g.θ i
  have hc := h.control ha (q.trial_energy x hi) (q.trial_load x hi)
  have hd := g.phaseTime_mem (z x) (k x) i
  refine ⟨?_,?_,hd.2.trans ht,?_⟩
  · unfold scaled
    rw [hb,hr]
    exact ha.mono (Set.Icc_subset_Icc_right hd.2)
  · rw [hb]
    exact Loss.shorten (hc.enlarge hu) hd
  unfold scaled
  rw [hr]
  exact g.damping i

theorem trial_cost (g : c.PacketSystem (fun j => σ j.val) (fun j => r j.val)
    (law b (support M))) (v : c.Path) (u : ℕ → Field σ r (support M) → ℝ)
    (hr : b.ρ = g.ρ i) :
    g.cost v u i = Weights.Cluster.loss (law b (support M)) (scaled b (support M))
      (g.arc v u i) 0 (g.phaseTime v u i) := by
  unfold scaled
  rw [hr]
  rfl

end Kirchhoff.Unified.Stage.PacketLoss
