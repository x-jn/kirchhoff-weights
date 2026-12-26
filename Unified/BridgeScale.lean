module

public import Unified.PacketBandsShot
public import Weights.ClusterPrepared
public import Unified.RestoreCalibration

@[expose] public section

/-! # One scale of spectral trials, simultaneously for every prefix -/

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

open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix)
open Metric Filter

variable {d : PacketScale s U w} {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

def Plan.Clear (u : Plan b μ K z) (R : ℝ) : Prop :=
  ∀ M : ℕ, Clock.PacketSystem.Clearance c.H c.T β₁ s.d u.ψ c.v
    (fun j : support M => Waits.freq R s.a j.val.1)
    (fun j => Waits.cutoff (μ/4) (s.trialS R) j.val.1)

theorem Plan.clear (u : Plan b μ K z) : ∀ᶠ R : ℝ in atTop, u.Clear R :=
  Clock.PacketSystem.eventual_clearance s.trial_family
    (div_pos u.band.positive (by norm_num)) (zero_le_one.trans c.large.le)
    c.time.le s.cuts.pos u.fits.uniform.radius.pos c.aperture.speed β₁

namespace PacketScale

/-- All statements use a single family of stopping times on the full box. -/
structure Opened (d : PacketScale s U w) (u : Plan b μ K z) (B C : ℝ)
    (cl : Clock Bool p (M+1)) (F : cl.Box)
    (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (τ : ℕ → ℝ) (stop : F.box → ℕ → d.fibers (support (M+1)) → ℝ) : Prop where
  centers : cl.Centers s.P (factors z) s.frame τ
  anchored : F.Anchored
  radius : ∀ l j, F.rad l j ≤ Waits.cutoff (μ/4) cl.short (cl.slotLabel l).1
  initial : F.E = E₁
  trials : (d.system c cl hN (fun _ => 1) hs).Trials (fun y : F.box => y.val) stop
    (stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))) c.H B C
  stops : (d.system c cl hN (fun _ => 1) hs).Stops (fun y : F.box => y.val)
    τ (fun _ => c.d) (fun _ => c.v) stop
  margin : ∀ t : F.box, ∀ i ≤ cl.N, s.d^2/2 ≤ cl.margin β₁ t.val i
  reference : ∀ t : F.box, ∀ i ≤ cl.N, s.δ^2/2 ≤ cl.margin β₁ t.val i
  speed : ∀ i < cl.N, (d.system c cl hN (fun _ => 1) hs).speed i *
    (3 * Weights.Cluster.tolerance (Waits.freq d.R s.a (cl.marked hN (i+1)).val.1)) ≤ c.v
  ceiling : ∀ i, F.E₀ i + F.energyRad i ≤ c.H

end PacketScale
end Damping.Clusters.Certified
