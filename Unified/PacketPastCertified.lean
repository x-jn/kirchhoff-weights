module

public import Unified.PacketPastData
public import Unified.PacketPastJoin
public import Unified.PacketPastMoments
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# Certified far-past transport for a packet shooting trial

The old path enters only through its period comparisons and
matching. The estimate also handles an empty past, both at the
first edge and when the selected width covers the entire prefix.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.HalfStay (Endpoint)
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Cluster (Band Packets)
open Kirchhoff.Weights.Old (Period)
open MeasureTheory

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
    {D : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : cl.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
    {f : X → cl.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support (M+1) → ℝ} {B C I₀ : ℝ}
    {Pold : ℕ → Period}

set_option maxHeartbeats 650000 in
theorem Plan.AtScale.packet_past (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : Weights.Phase.outgoing S₀ H₁ e = out)
    (hp : Allowed S₀ H₁ (width K) out)
    (hclock : cl = cl₀)
    (q : g.Trials f κ L c.H B C) (x : X)
    (ht : g.T ≤ c.T) (hm : g.Moments c.H L)
    (hs : 2 * |(1+b.Z)*I₀| * Stage.amplitude s.a (μ/4) (width K) * total s.a R V₁ H₁ ≤ 1)
    (hold : ∀ j < cl.center M, g.TracksPeriod (f x) (κ x) j b.Z
      (I₀ * cl.trialWeight s.a R (μ/4) V₁ K j) (Pold j))
    (hj : ∀ j, j+1 < cl.center M → (Pold j).curve 1 = (Pold (j+1)).curve 0)
    (hband : PreparedBands route₀ S₀ H₁ e K (M+1)
      (g.external s.a R β₁ γ ω (f x) (κ x)) u.q.B u.q.c u.θ μ)
    (i : Label) (hi : introEdge i < M+1) (hl : 1 ≤ i.1)
    (v : Directions.Plane) (hv : ‖v‖ = 1) (hv' : Endpoint ((route₀).U i (introEdge i)) .past v) :
    let A₀ := g.external s.a R β₁ γ ω (f x) (κ x)
    let l := pastStart S₀ H₁ e K i
    let r' := pastStop S₀ H₁ e i
    let d := pastDivisors route₀ S₀ H₁ e K A₀ i
    Passive.PastData (A₀ i) (g.phaseTime (f x) (κ x)) d v l r' u.q.A u.q.B u.q.c u.q.d
      μ (μ/4) (H₁ (i.1-1)) ∧
    (i ≠ (1,Letter.F) → Real.exp (2*μ*H₁ (i.1-1)) ≤ divisor d 0 (r'-l)) := by
  subst cl
  have hg := b.guide u.band.chosen s.r le_rfl
  exact q.past_data (P := Pold) (I := I₀) (ω := ω) (z := route₀) x b.constants hw.energy.toReady hp hw.transfer u.band.width ht hm hs
    hold hj he hg.route hg.rate u.band.positive.le u.secondary.past u.secondary.duration
    hband i ((hw.frequencies ω hω).labels i) hi hl v hv hv'

open Plan.AtScale (packet_past)

end Damping.Clusters.Certified
