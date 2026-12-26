module

public import Unified.PacketBandsScale
public import Unified.PacketBands
public import Weights.ClusterLaunch
public import Unified.InverseIdealClock
public import Damping.SpectralOldReading

@[expose] public section

/-!
# Data of a solved nonempty packet trial

All retained quantities are projections of the same trial point.
The external table includes tests at labels outside the finite support.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

structure PacketShot (d : PacketScale s U w) (c : ClockBounds s) (p M : ℕ) [NeZero p] where
  cl : Clock Bool p M
  fixed : cl = signedClock s.P p M (s.trialS d.R) (s.trialH d.R) cl.out
  start : 0 < cl.N
  schedule : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long
  θ : ℕ → ℝ
  τ : ℕ → ℝ
  box : cl.Box
  stop : box.box → ℕ → d.fibers (support M) → ℝ
  t : box.box
  target : cl.State

namespace PacketShot

variable {d : PacketScale s U w} (x : PacketShot d c p M)

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

abbrev g := d.system c x.cl x.start x.θ x.schedule
abbrev path := x.t.val
abbrev κ := x.stop x.t

abbrev transfer := x.g.external s.a d.R β₁ γ d.ω x.path x.κ
abbrev periods := x.g.phasePeriod x.path x.κ
abbrev point := x.g.pointAt x.path x.κ

theorem short : x.cl.short = s.trialS d.R := congrArg Clock.short x.fixed
theorem long : x.cl.long = s.trialH d.R := congrArg Clock.long x.fixed

theorem determinant (i : Label) (j : ℕ) : (x.transfer i j).det = 1 :=
  x.g.external_det s.a d.R β₁ γ d.ω x.path x.κ i j

structure Valid (x : PacketShot d c p M) (u : Plan b μ K z) (B C : ℝ)
    (e : ℕ → ℕ) : Prop where
  outgoing : Weights.Phase.outgoing (s.trialS d.R) (s.trialH d.R) e = x.cl.out
  sign : x.θ = fun _ => 1
  anchored : x.box.Anchored
  radius : ∀ l j, x.box.rad l j ≤ Waits.cutoff (μ/4) x.cl.short (x.cl.slotLabel l).1
  initial : x.box.E = E₁
  centers : x.cl.Centers s.P (factors z) s.frame x.τ
  trials : x.g.Trials (fun y : x.box.box => y.val) x.stop
    (stageWeight d.R s.a x.cl.short x.cl.long x.cl.out (support M)) c.H B C
  stops : x.g.Stops (fun y : x.box.box => y.val) x.τ (fun _ => c.d) (fun _ => c.v) x.stop
  margin : ∀ i ≤ x.cl.N, s.d^2/2 ≤ x.cl.margin β₁ x.path i
  agreement : (x.cl.packetPath x.path x.κ).Agreement x.g.elastic x.g.damping x.g.time
    (x.cl.marked x.g.start) x.g.θ x.cl.N

end PacketShot
end Damping.Clusters.Certified

