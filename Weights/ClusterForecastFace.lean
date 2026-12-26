module

public import Weights.ClusterForecastNear
public import Weights.ClusterForecastStart
public import Unified.PacketSampleState

@[expose] public section

/-!
# Face at a forecast reading

The face keeps the physical law of the trial. No endpoint matching
or auxiliary reference flow is used to build it.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade MeasureTheory Set Weights.Cluster
open Arc (PacketFace)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : Label → Param} {r : Label → ℝ} {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → PacketLoss.Field D r (support (M+1)) → ℝ}
    {H B C : ℝ} {L : ℕ → support (M+1) → ℝ} {τ w m : ℕ → ℝ}

local notation "e" => Fin.last M
local notation "I" => support (M+1)
local notation "A" => activeAt M

theorem Trials.last_face (q : g.Trials z κ L H B C)
    (stop : g.Stops z τ w m κ) (x : X) {i j : c.Time e} (hj : j.val = i.val+1)
    (hb : g.β = b.β) (hH : 2 ≤ H) (hr : |g.ρ (c.stamp e i)| ≤ 1)
    (hρ : ∀ k ∈ A, |g.labelRate (c.stamp e i) k| ≤ H)
    (hd : ∀ k ∈ A, g.labelDrag (c.stamp e i) k ∈ Icc 0 H) :
    let s := c.stamp e i
    PacketFace A (Damping.Arcs.ceiling H) g.T (τ s) (w s) (g.θ (s+1)) (m s) (c.inputAxis e j)
      (PacketLoss.law b I) b.β (phase (fun j : I => D j.val) (fun j => r j.val) (g.ρ s))
      (g.arc (z x) (κ x) s) (g.phaseTime (z x) (κ x) s) := by
  rw [← hb]
  exact q.face stop x _ hj hH hr hρ hd

theorem source_last (g : c.PacketSystem (fun j => D j.val) (fun j => r j.val)
      (fun j => b.ν j.val))
    (y : c.Path) (k : ℕ → PacketLoss.Field D r I → ℝ)
    (i : c.Time e) (hb : g.β = b.β) :
    g.sourceParams y k e i =
      reading (PacketLoss.law b I) (retained (M+1) A) b.β (g.arc y k (c.stamp e i) 0) := by
  rw [← hb]
  exact g.sourceParams_eq y k e i

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
