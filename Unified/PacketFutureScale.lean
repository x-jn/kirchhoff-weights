module

public import Unified.PacketBandsScale
public import Unified.PacketInverse
public import Unified.PacketPastMoments

@[expose] public section

/-!
# Packet scales in the two exterior estimates

The truncated laws, point evaluations and active moment caps all
refer to the same windows. The representative may be chosen anywhere
in its prescribed phase interval subject to the frequency rounding.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {cl : Clock Bool p M}

theorem centre (d : PacketScale s U w) (c : ClockBounds s)
    (hN : 0 < cl.N) (θ : ℕ → ℝ) (hs : Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (x : cl.Path) (κ : ℕ → d.fibers (support M) → ℝ) :
    (d.system c cl hN θ hs).Centre (1/2000) γ d.ω x κ s.a d.R :=
  Clock.stage_centre d.F beta_pos beta_one c.time.le d.inside hN θ hs x κ

theorem AtPlan.moments (h : d.AtPlan u B C)
    (hN : 0 < cl.N) (θ : ℕ → ℝ) (hs : Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (hS : cl.short = s.trialS d.R) (hH : cl.long = s.trialH d.R) :
    (d.system c cl hN θ hs).Moments c.H
      (stageWeight d.R s.a cl.short cl.long cl.out (support M)) := by
  refine Clock.stage_moments (L := s.L) d.F beta_pos beta_one c.time.le d.inside hN θ hs ?_
    Clock.small_sqrt_reference d.readings.cap d.readings.active
  rw [hS,hH]
  exact h.hw.frequencies d.ω h.hω

end Damping.Clusters.Certified.PacketScale
