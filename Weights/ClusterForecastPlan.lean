module

public import Weights.ClusterForecastThreshold
public import Weights.ClusterForecastCost
public import Damping.SpectralPacketRates

@[expose] public section

/-!
# Eventual thresholds for the last-edge comparison

The history constants depend on the fixed plan. The radius of each
frequency cell and the size of the clock remain free.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Unified.Forecast.Packet (historySize historyBound Threshold)
open Filter

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R C : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

namespace Plan

variable (u : Plan b μ K z)

def flightSize := historySize c.H c.T b.Z u.oldRate u.κ.A u.j.D

def flightBound (C : ℝ) := historyBound u.flightSize C u.oldRate μ

def PacketNew (C R : ℝ) : Prop :=
  Threshold s.a R (μ/4) (1/2000) c.H (u.flightBound C)
    (s.trialU R) (s.trialS R) (s.trialH R) K (width K)

theorem packetNew (C : ℝ) : ∀ᶠ R in atTop, u.PacketNew C R :=
  Forecast.Packet.threshold_eventually (X := u.flightBound C) s.trial_family
    (div_pos u.band.positive (by norm_num)) _ (zero_lt_one.trans c.large).le
    (Forecast.Packet.historyBound_one ..) K (width K)

theorem flight_time : c.T ≤ u.flightSize := (le_max_right ..).trans (le_max_left ..)

theorem flight_cap : Arcs.ceiling c.H ≤ u.flightSize :=
  (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))

variable {u} {S V : ℕ → ℝ}

theorem PacketNew.schedule (h : u.PacketNew C R)
    (hs : S = s.trialS R) (hv : V = s.trialH R) :
    Threshold s.a R (μ/4) (1/2000) c.H (u.flightBound C) (s.trialU R) S V K (width K) := by
  rw [hs,hv]
  exact h

end Plan
end Damping.Clusters.Certified
