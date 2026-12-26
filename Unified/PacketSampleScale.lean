module

public import Unified.PacketSampleSchedule
public import Unified.PacketSamplePlan
public import Unified.PacketBandsScale
public import Damping.SpectralPacketPast

@[expose] public section

/-!
# Specialization of the moving period estimate to a selected scale

The same clock and band parameters are used for the time window,
the rate bounds and the trial drift.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors anchor)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

namespace PacketScale

open MeasureTheory
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Cascade.EdgeTypes (I)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift pureWeight)
open Damping.Transfer.Modal (PacketSample)

variable {B C : ℝ} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {t : PacketSample cl s.X (factors z) (closedBall anchor u.ν)}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))

variable {X : Type*} [TopologicalSpace X] {f : X → cl.Path}
    {κ : X → ℕ → d.fibers (support (M+1)) → ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 480000 in
theorem AtPlan.sample_close (h : d.AtPlan u B C) (hp : u.Past C d.R)
    (hS : cl.short = S₁) (hH : cl.long = H₁)
    (hτ : cl.Centers s.P b₁ s.frame τ)
    (q : (sys).Trials f κ L₁ c.H B C)
    (ht : (sys).Stops f τ (fun _ => c.d) (fun _ => c.v) κ)
    (x : X) (hmatch : cl.Matches (f x)) (hsmall : cl.Small (μ/4) (f x))
    (hY : t.Y = (f x).1) (hparams : t.params = (sys).sourceParams (f x) (κ x)) :
    t.PacketClose d.R c.sampleGain V₁ ((sys).phasePeriod (f x) (κ x)) := by
  have hC : 2 ≤ c.H := by linarith only [c.limits.lower]
  have hw : Ready s.a d.R (μ/4) V₁ cl.short cl.long K := by
    rw [hS,hH]
    exact h.budget.ready
  have hf : Damping.Sparse.FrequencyBox s.a d.R β₁ s.A s.L c.H d.ω γ V₁ cl.short cl.long := by
    rw [hS,hH]
    exact h.hw.frequencies d.ω h.hω
  have hm : Loss.Moments s.a d.R (μ/4) 2 cl.short := by
    rw [hS]
    exact hp.budget.passive
  have hJ : ∀ q ∈ closedBall anchor u.ν, c.J * dist q anchor ≤ c.d := by
    intro y hy
    exact (mul_le_mul_of_nonneg_left ((mem_closedBall.mp hy).trans u.inner)
      (zero_le_one.trans c.calibrated.one)).trans
      (u.window.trans (by linarith only [c.aperture.width]))
  exact t.packet_close («sys» := sys) (z := f) (κ := κ) (a₀ := β₁) (ω := d.ω) (γ := γ)
    (U := V₁) (R := d.R) (d := c.d) (ξ := c.v) (A := s.A) (F := s.L)
    q ht x hY hparams hmatch hsmall c.calibrated hC
    (closedBall_subset_closedBall (u.inner.trans u.outer)) u.band.chosen.factor_inside hτ hJ
    rfl rfl h.hω hw hf h.budget.exponent hm (fun _ => rfl)

end PacketScale
end Damping.Clusters.Certified
