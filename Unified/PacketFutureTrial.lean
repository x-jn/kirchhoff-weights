module

public import Unified.PacketFuturePrepared
public import Unified.PacketFutureScale

@[expose] public section

/-!
# The two prepared directions on a spectral trial box

No endpoint agreement of the trial being tested is required. The
matching and the old-period comparisons concern the prior segment.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param factors itinerary anchor)
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (tameSum pureWeight)
open Damping.Transfer.Modal (PacketSample)
open MeasureTheory Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {e out : ℕ → ℕ}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {cl : Clock Bool p (M+1)}

local notation "β₁" => (1/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁

variable {hN : 0 < cl.N} {θ τ : ℕ → ℝ}
    {hs : Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {X : Type*} [TopologicalSpace X] {f : X → cl.Path}
    {κ : X → ℕ → d.fibers (support (M+1)) → ℝ} {A ρ I₀ : ℝ}
    {Pold : ℕ → Weights.Old.Period}
    {t : PacketSample cl s.X (factors z) (closedBall anchor ρ)}

local notation "g₁" => d.system c cl hN θ hs
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem AtPlan.trial_data (h : d.AtPlan u B C)
    (he : Weights.Phase.outgoing S₀ H₁ e = out)
    (hp : Allowed S₀ H₁ (width K) out)
    (hclock : cl = signedClock s.P p (M+1) S₀ H₁ out)
    (hτ : cl.Centers s.P b₁ s.frame τ)
    (q : (g₁).Trials f κ L₁ c.H B C)
    (hstop : (g₁).Stops f τ (fun _ => c.d) (fun _ => c.v) κ)
    (x : X)
    (hsmall : 2 * |(1+b.Z)*I₀| * Stage.amplitude s.a (μ/4) (width K) *
      total s.a d.R V₁ H₁ ≤ 1)
    (hold : ∀ j < cl.center M, (g₁).TracksPeriod (f x) (κ x) j b.Z
      (I₀ * cl.trialWeight s.a d.R (μ/4) V₁ K j) (Pold j))
    (hj : ∀ j, j+1 < cl.center M → (Pold j).curve 1 = (Pold (j+1)).curve 0)
    (hr : ρ ≤ s.r)
    (hclose : t.PacketClose d.R A V₁ ((g₁).phasePeriod (f x) (κ x)))
    (ht : 2*b.Y^2 * (max 1 A * (2 * tameSum (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out)
      t.params t.Y t.refState)) ≤ 1)
    (hband : PreparedBands route₀ S₀ H₁ e K (M+1)
      ((g₁).external s.a d.R β₁ γ d.ω (f x) (κ x)) u.q.B u.q.c u.θ μ) :
    Passive.PacketData u.q (μ/4) μ S₀ H₁ e K (M+1)
      ((g₁).external s.a d.R β₁ γ d.ω (f x) (κ x)) ((g₁).phaseTime (f x) (κ x)) route₀ := by
  have hm := h.moments hN θ hs (congrArg Clock.short hclock) (congrArg Clock.long hclock)
  have hd := b.packet_times u.band.chosen hτ q hstop (fun _ _ => c.aperture.radius) x
  exact h.hw.packet_data h.hω he hp q x le_rfl hm hsmall hold hj
    hd hr hclose ht hband hclock

end Damping.Clusters.Certified.PacketScale
