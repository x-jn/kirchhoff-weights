module

public import Unified.PacketInverseTight
public import Unified.PacketArcRadii

@[expose] public section

/-!
# Choosing the active budget from the uniform frozen output estimate
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Arc.StoppedSignal

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

theorem ClockBounds.packet_output_nonneg (c : ClockBounds s) :
    0 ≤ packetNew s.A c.H c.T c.v := by
  have hh := c.large.le.trans (Arcs.ceiling_ge (zero_le_one.trans c.large.le))
  have hp := zero_le_one.trans hh
  have ht := c.time.le
  exact mul_nonneg ((operatorFactor_nonneg hp ht).trans (outputFactor_ge hh ht))
    (mul_nonneg (zero_le_one.trans (alignFactor_bounds hp ht c.aperture.speed).1)
      (zero_le_one.trans (le_max_left ..)))

theorem BandChoice.tight_output (h : BandChoice b μ K z) (V : ℝ) :
    Nonempty (s.TightPlan μ z (packetNew s.A c.H c.T c.v) V) :=
  h.chosen.tight_plan h.positive V c.packet_output_nonneg

end Damping.Clusters.Certified
