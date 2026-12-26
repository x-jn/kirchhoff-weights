module

public import Unified.PacketLossRead
public import Unified.PacketLossBudget
public import Unified.PacketLossPartition
public import Unified.PacketLossMode
public import Weights.ClusterForecastFlow

@[expose] public section

/-!
# Common physical inputs for a new edge

The trial packet lives over the finite support I. Its scale and
spectral laws agree with the ones used by the retained trajectories.
The initial estimates are on pairs, before solving either equation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Band Param phase second central centre rigidity OnArc dissipative)
open Forecast (Orbit)
open Forecast.Packet (Scale State trace)
open Damping.Arcs (Control Damped amp)
open Damping.Waits (cutoff freq)
open Finset

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {p : Orbit Label} {s : State σ r} {A I : Finset Label}
    {H B D a R α e q : ℝ} {S : ℕ → ℝ} {j : ℕ}
    {z : ℝ → Field σ r I}

def ratio (a R : ℝ) (j : ℕ) (i : Label) := (Damping.Waits.freq R a j)⁻¹ * Damping.Waits.freq R a i.1

theorem extra_eq (κ : Loss.Compact) (a R α : ℝ) (S : ℕ → ℝ) (j : ℕ) (i : Label) :
    extra κ a R α S j i = 2*κ.U^2 * (ratio a R j i * cutoff α S i.1 ^ 2) := by
  unfold extra ratio
  ring

structure Window (b : Scale σ r) (z : ℝ → Field σ r I) (D H : ℝ) : Prop where
  arc : OnArc (law b I) b.β (scaled b I) z (Set.Icc 0 D)
  control : Control H D (rigidity (law b I) b.β z)
  stop : D ≤ H
  sign : dissipative (law b I) (scaled b I)

structure Alignment (b : Scale σ r) (p : Orbit Label) (z : ℝ → Field σ r I)
    (A : Finset Label) (D e : ℝ) : Prop where
  length : |D-p.duration| ≤ e
  field : ∀ t, t ∈ Set.Icc 0 D → t ∈ Set.Icc 0 p.duration →
    |rigidity (law b I) b.β z t - p.coeff t| ≤ e
  velocity : ∀ t, t ∈ Set.Icc 0 D → t ∈ Set.Icc 0 p.duration → ∀ i : I, i.val ∈ A →
    abs (|(central (z t) i).2| - |padded p i.val t|) ≤ e

structure Retained (b : Scale σ r) (s : State σ r) (z : ℝ → Field σ r I)
    (B q ε e : ℝ) (i : I) : Prop where
  rate : ∀ x : Band (σ i.val) (r i.val), |Forecast.Packet.freq b x.val| ≤ 1
  positive : ∀ x : Band (σ i.val) (r i.val), 0 < x.val.1
  drag : ∀ᵐ x ∂b.ν i.val, |Forecast.Packet.drag b x.val| ≤ q*B
  actual : ∀ x, ‖z 0 i x‖ ≤ B * ε
  forecast : ∀ x, ‖s.z i.val x‖ ≤ ε
  gap : ∀ x, ‖z 0 i x - s.z i.val x‖ ≤ 2*e

structure Centered (b : Scale σ r) (z : ℝ → Field σ r I)
    (B q scale ε : ℝ) (i : I) : Prop where
  drag : 0 ≤ b.d i.val ∧ b.d i.val ≤ q*B
  off : ∀ᵐ x ∂b.ν i.val, |Forecast.Packet.drag b x.val| ≤ B*scale
  rate : ∀ x : Band (σ i.val) (r i.val),
    |Forecast.Packet.freq b x.val - Forecast.Packet.freq b (σ i.val)| ≤ ε^2
  tilt : ∀ x : Band (σ i.val) (r i.val),
    |Forecast.Packet.drag b x.val - b.d i.val| ≤ ε^2
  narrow : ∀ x : Band (σ i.val) (r i.val),
    |Forecast.Packet.drag b x.val - b.d i.val| ≤ scale * ε^2
  amplitude : ∀ x, ‖z 0 i x‖ ≤ B
  oscillation : ∀ x, ‖z 0 i x - central (z 0) i‖ ≤ ε^2

structure Recent (b : Scale σ r) (z : ℝ → Field σ r I)
    (B scale ε : ℝ) (i : I) : Prop where
  drag : ∀ᵐ x ∂b.ν i.val, |Forecast.Packet.drag b x.val| ≤ B*scale
  amplitude : ∀ x, ‖z 0 i x‖ ≤ B * ε

end Kirchhoff.Unified.Stage.PacketLoss
