module

public import Unified.PacketForecastPeriodicSigned
public import Unified.PacketForecastSwitch
public import Unified.PacketForecastReady

@[expose] public section

/-! # Periodic data on the selected new edge of a packet plan -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (Band spectralParam)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

open Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Finset Metric

variable {R : ℝ} {ω : Label → ℝ} {out : ℕ → ℕ} {τ : ℕ → ℝ}
    {X : Label → Weights.Cluster.Param} {r : Label → ℝ} {g : Forecast.Packet.Scale X r}
    {t : Forecast.Packet.State X r}

local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out
local notation "A₀" => Forecast.Native.physical s.m s.a 1 (18/5) ω R
local notation "φ₀" => (fun e => signedValue (factors z) s.X s.frame
  (UniformInverse.Layout.kind (Clock.m cl₀) e))
local notation "P₀" => Forecast.inClock s.a M M (A₀ M)
local notation "P₁" => Forecast.inClock s.a M (M+1) (A₀ (M+1))
local notation "q₀" j => Forecast.Packet.params g P₀ P₁ t (out M) (j-Clock.center cl₀ M)
local notation "o₀" j => Forecast.Packet.leg g P₀ P₁ t (out M) (j-Clock.center cl₀ M)
local notation "f₀" => Clock.center cl₀ M + out M

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem Plan.AtScale.packet_periodic (h : u.AtScale R)
    (hw : ∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1)
    (hp : Allowed S₀ H₁ (width K) out)
    (hτ : (cl₀).Centers s.P (factors z) s.frame τ)
    (hm : Forecast.Packet.Model s.a R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ V₁ S₀ H₁
      K (width K) M g (closedBall (β₁,E₁) s.δ) (A₀ M) (A₀ (M+1)) t)
    {j : ℕ} (hj : j ∈ Ico (Clock.center cl₀ M) (cl₀).N)
    (hgate : Arcs.Gate c.T (τ j) c.d 1 c.v)
    (hgap : Loss.modelGap μ f₀ j < u.η) :
    Nonempty ((cl₀).PacketPeriodic (q₀ j) (o₀ j) φ₀ s.a R μ c.H c.T c.m c.v c.d s.J
      ω 1 τ f₀ j) := by
  have hr := s.room.toSectionRoom.toJointRoom
  have hquad := h.phase.setup.quad ω hw M
  have hbox := (h.frequencies ω hw).boxes (M+1) M
  have hq : (q₀ j) ∈ closedBall (β₁,E₁) u.ξ :=
    Clock.packet_near (c := cl₀) (F := A₀) hm hp (mem_Ico.mp hj).2.le
  have hs := Clock.packet_switch (F := A₀) (b := g) (t := t) (a := s.a)
    hj (hgap.trans_le u.primary.leading.small)
  change (o₀ j) = _ at hs
  rw [hs]
  exact Clock.packet_signed_periodic (s := j) (out := out) hr.toRoom
    (Select.marked_patches hr) u.band.small.le (by norm_num) (by norm_num)
    h.small u.band.chosen.factor_inside hw hquad s.low_sign c.parameters c.marks c.velocity
    c.aperture.small h.timer u.primary.leading.small u.timer u.neighborhood hτ hj hgate hbox hq hgap

end Damping.Clusters.Certified
