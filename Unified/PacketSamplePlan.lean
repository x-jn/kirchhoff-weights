module

public import Unified.TrialPlan
public import Unified.PacketSampleAligned
public import Unified.PacketSampleFlux
public import Unified.PacketSampleTame

@[expose] public section

/-!
# Fixed overhead of the moving packet reference

All constants in the extra tameness threshold are chosen at the
clock and band stages. The large scale can therefore be selected
after the waiting family and before the first finite section.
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

open Damping.Transfer (samplePrice alignmentPrice)
open Damping.Arcs (ceiling)
open Kirchhoff.Weights.Cluster (driftPrice)

/-- Payment for the rounded frequency, central damping and variation
of the stiffness contributed by the spectral packets. -/
def ClockBounds.sampleCost (c : ClockBounds s) :=
  max 1 (driftPrice (ceiling c.H) c.T s.A)

def ClockBounds.sampleGain (c : ClockBounds s) :=
  alignmentPrice (ceiling c.H) c.T c.v * samplePrice (ceiling c.H) (2*s.δ) * c.sampleCost

def BandBounds.sampleTolerance (b : BandBounds c) :=
  (1 + 2*b.Y^2 * max 1 c.sampleGain)⁻¹

theorem BandBounds.sample_small (b : BandBounds c) :
    2*b.Y^2 * (max 1 c.sampleGain * b.sampleTolerance) ≤ 1 := by
  have h : 0 ≤ 2*b.Y^2 * max 1 c.sampleGain := by positivity
  rw [← mul_assoc,sampleTolerance,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only

def Plan.SampleAt (u : Plan b μ K z) (R : ℝ) :=
  Bootstrap.TrialScale s.a R (μ/4) μ (1/2000) u.ν u.D u.q.J u.κ.leading
    s.J b.drift b.sampleTolerance K (width K) (s.trialU R) (s.trialS R) (s.trialH R)

theorem Plan.sample_at (u : Plan b μ K z) : ∀ᶠ R in atTop, u.SampleAt R := by
  have hμ := u.band.positive
  have hp : 0 < b.sampleTolerance := by unfold BandBounds.sampleTolerance; positivity
  exact Bootstrap.trial_scales s.trial_family (by positivity) (by linarith)
    (by norm_num) u.fits.budget.inside u.fits.budget.upper (zero_le_one.trans u.accuracy)
    u.q.hJ u.κ.leading_nonneg c.calibrated.room.bound.le (le_max_left ..) hp K (width K)

end Damping.Clusters.Certified
