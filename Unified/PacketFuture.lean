module

public import Unified.PacketFutureData
public import Unified.PacketFutureTimes
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# Certified far-future transport for a packet shooting trial

The exterior product uses the measured packet field of the very same
trial as the prepared bands. It works also for a label not tested by
any of the equations of the finite packet system.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.HalfStay (Endpoint)
open Kirchhoff.Weights.Coupled (Param factors itinerary anchor)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Cluster (Band Packets)
open Kirchhoff.Gevrey.Averaging (Admissible)
open Kirchhoff.Unified.Stage.Bootstrap (tameSum pureWeight)
open Damping.Transfer.Modal (PacketSample)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "cl₀" => signedClock s.P p M S₀ H₁ out
local notation "route₀" => itinerary s.P b₁

variable {cl : Clock Bool p M}
    {D : support M → Weights.Cluster.Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : cl.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {f : X → cl.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support M → ℝ} {B C H A ρ : ℝ}
    {t : PacketSample cl s.X (factors z) (closedBall anchor ρ)}

set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_future (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : Weights.Phase.outgoing S₀ H₁ e = out)
    (hp : Allowed S₀ H₁ (width K) out)
    (hclock : cl = cl₀)
    (q : g.Trials f κ L H B C) (x : X)
    (hh : Arcs.ceiling H ≤ b.Z)
    (hd : ∀ j < cl.N, Admissible b.Z (g.phaseTime (f x) (κ x) j))
    (hr : ρ ≤ s.r)
    (hclose : t.PacketClose R A V₁ (g.phasePeriod (f x) (κ x)))
    (ht : 2*b.Y^2 * (max 1 A * (2 * tameSum (pureWeight cl.m s.a R V₁ cl.short cl.long cl.out)
      t.params t.Y t.refState)) ≤ 1)
    (hband : PreparedBands route₀ S₀ H₁ e K M
      (g.external s.a R β₁ γ ω (f x) (κ x)) u.q.B u.q.c u.θ μ)
    (i : Label) (hl : removeEdge i+1 ≤ M)
    (w : Directions.Plane) (hv : ‖w‖ = 1) (hv' : Endpoint ((route₀).U i (removeEdge i+1)) .future w) :
    let A₀ := g.external s.a R β₁ γ ω (f x) (κ x)
    Passive.FutureData (A₀ i) (g.phaseTime (f x) (κ x))
      (futureDivisors route₀ S₀ H₁ e K M A₀ i) w
      (futureStart S₀ H₁ e i) (futureStop S₀ H₁ e K M i)
      (middle S₀ H₁ e M) u.q.B u.q.c (μ/4) (S₀ i.1) := by
  have hS : S₀ = cl.short := (congrArg Clock.short hclock).symm
  have hH : H₁ = cl.long := (congrArg Clock.long hclock).symm
  have ho : out = cl.out := (congrArg Clock.out hclock).symm
  have hf := hw.frequencies ω hω
  have hb := hw.transfer
  have hgr := hw.growth
  rw [hS,hH,ho] at hp he
  rw [hS] at hgr
  rw [hS,hH] at hf hb hband ⊢
  have hα : 0 < μ/4 := div_pos u.band.positive (by norm_num)
  have hg := b.guide u.band.chosen ρ hr
  exact q.future_data (s := t) (ω := ω) (e := e) x b.constants hg
    hf hp he hb u.band.width s.exponent hgr
    hα hh hd hclose ht hband i hl w hv hv'

end Damping.Clusters.Certified
