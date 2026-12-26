module

public import Unified.TrialPlan
public import Weights.ClusterStage
public import Damping.SpectralReadings

@[expose] public section

/-!
# Spectral data fixed before all finite branches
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

structure PacketScale (s : Certified γ φ) (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (w : Y → ℝ) where
  R : ℝ
  cent : Label → ℝ
  ω : Label → ℝ
  F : Narrow Label U w γ cent (fun i => Waits.freq R s.a i.1)
  inside : ∀ i, ω i ∈ phaseWindow γ (cent i) (Waits.freq R s.a i.1)
  readings : F.Readings φ s.a R s.A s.L s.k

namespace PacketScale

structure AtPlan (d : PacketScale s U w) (u : Plan b μ K z) (B C : ℝ) : Prop where
  hw : u.AtScale d.R
  hω : ∀ i, |d.ω i - d.R * Ω s.a 1 (18/5) (factors z) i| ≤ 1
  budget : FrequencyBudget s.a d.R (μ/4) s.A c.H c.T B C
    (s.trialU d.R) (s.trialS d.R) (s.trialH d.R) K (width K)
  fieldCap : 1/2000 + c.H + 1 ≤ B
  timeCap : c.T ≤ B
  frequencyCap : s.A + 4 ≤ C
  energyCap : 2*c.H ≤ C

variable (d : PacketScale s U w)

abbrev radius (i : Label) : ℝ := Waits.freq d.R s.a i.1

abbrev fibers (I : Finset Label) :=
  Narrow.partialCurves (1/2000) γ d.ω d.radius I

theorem beta_pos : (0:ℝ) < 1/2000 := by norm_num
theorem beta_one : (1/2000:ℝ) ≤ 1 := by norm_num

abbrev system (c : ClockBounds s) (cl : Clock Bool p M)
    (hN : 0 < cl.N) (θ : ℕ → ℝ)
    (hs : Kirchhoff.Unified.Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long) :=
  cl.stageSystem d.F beta_pos beta_one c.time.le d.inside hN θ hs

end PacketScale
end Damping.Clusters.Certified

