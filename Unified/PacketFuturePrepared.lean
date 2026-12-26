module

public import Unified.PacketFuture
public import Unified.PacketPastCertified
public import Unified.PacketInverse

@[expose] public section

/-!
# The two exterior estimates for the same packet trial

The time table, test matrices and prepared lines are shared. The
additional past expansion is available from `packet_past`.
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
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out
local notation "route₀" => itinerary s.P b₁

variable {cl : Clock Bool p (M+1)}
variable {D : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : cl.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {f : X → cl.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support (M+1) → ℝ} {B C A ρ I₀ : ℝ}
    {Pold : ℕ → Weights.Old.Period}
    {t : PacketSample cl s.X (factors z) (closedBall anchor ρ)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_data (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : Weights.Phase.outgoing S₀ H₁ e = out)
    (hp : Allowed S₀ H₁ (width K) out)
    (q : g.Trials f κ L c.H B C) (x : X)
    (hT : g.T ≤ c.T) (hm : g.Moments c.H L)
    (hs : 2 * |(1+b.Z)*I₀| * Stage.amplitude s.a (μ/4) (width K) * total s.a R V₁ H₁ ≤ 1)
    (hold : ∀ j < cl.center M, g.TracksPeriod (f x) (κ x) j b.Z
      (I₀ * cl.trialWeight s.a R (μ/4) V₁ K j) (Pold j))
    (hj : ∀ j, j+1 < cl.center M → (Pold j).curve 1 = (Pold (j+1)).curve 0)
    (hd : ∀ j < cl.N, Admissible b.Z (g.phaseTime (f x) (κ x) j))
    (hr : ρ ≤ s.r)
    (hclose : t.PacketClose R A V₁ (g.phasePeriod (f x) (κ x)))
    (ht : 2*b.Y^2 * (max 1 A * (2 * tameSum (pureWeight cl.m s.a R V₁ cl.short cl.long cl.out)
      t.params t.Y t.refState)) ≤ 1)
    (hband : PreparedBands route₀ S₀ H₁ e K (M+1)
      (g.external s.a R β₁ γ ω (f x) (κ x)) u.q.B u.q.c u.θ μ)
    (hclock : cl = cl₀ := by rfl) :
    Passive.PacketData u.q (μ/4) μ S₀ H₁ e K (M+1)
      (g.external s.a R β₁ γ ω (f x) (κ x)) (g.phaseTime (f x) (κ x)) route₀ := by
  refine ⟨?_,?_⟩
  · exact fun i hi hl v hv hv' =>
      (hw.packet_past hω he hp hclock q x hT hm hs hold hj hband i hi hl v hv hv').1
  · exact fun i _ hl v hv hv' =>
      hw.packet_future hω he hp hclock q x b.ceiling hd hr hclose ht hband i hl v hv hv'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_data_of_clock (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : Weights.Phase.outgoing S₀ H₁ e = out)
    (hp : Allowed S₀ H₁ (width K) out)
    (hclock : cl = cl₀)
    (q : g.Trials f κ L c.H B C) (x : X)
    (hT : g.T ≤ c.T) (hm : g.Moments c.H L)
    (hs : 2 * |(1+b.Z)*I₀| * Stage.amplitude s.a (μ/4) (width K) * total s.a R V₁ H₁ ≤ 1)
    (hold : ∀ j < cl.center M, g.TracksPeriod (f x) (κ x) j b.Z
      (I₀ * cl.trialWeight s.a R (μ/4) V₁ K j) (Pold j))
    (hj : ∀ j, j+1 < cl.center M → (Pold j).curve 1 = (Pold (j+1)).curve 0)
    (hd : ∀ j < cl.N, Admissible b.Z (g.phaseTime (f x) (κ x) j))
    (hr : ρ ≤ s.r)
    (hclose : t.PacketClose R A V₁ (g.phasePeriod (f x) (κ x)))
    (ht : 2*b.Y^2 * (max 1 A * (2 * tameSum (pureWeight cl.m s.a R V₁ cl.short cl.long cl.out)
      t.params t.Y t.refState)) ≤ 1)
    (hband : PreparedBands route₀ S₀ H₁ e K (M+1)
      (g.external s.a R β₁ γ ω (f x) (κ x)) u.q.B u.q.c u.θ μ) :
    Passive.PacketData u.q (μ/4) μ cl.short cl.long e K (M+1)
      (g.external s.a R β₁ γ ω (f x) (κ x)) (g.phaseTime (f x) (κ x)) route₀ := by
  have hS : cl.short = S₀ := congrArg Clock.short hclock
  have hH : cl.long = H₁ := congrArg Clock.long hclock
  rw [hS,hH]
  exact hw.packet_data hω he hp q x hT hm hs hold hj hd hr hclose ht hband hclock

end Damping.Clusters.Certified
