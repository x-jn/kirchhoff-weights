module

public import Damping.SpectralPacketRates
public import Damping.SpectralOldActual
public import Unified.PacketPastWeight
public import Unified.PacketSampleTerminal

@[expose] public section

/-!
# One threshold for all retained histories
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

open Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (Clearance eventual_clearance)
open MeasureTheory

variable {u : Plan b μ K z} {B C R : ℝ}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ} {d : PacketScale s U w}

structure Plan.Past (u : Plan b μ K z) (C R : ℝ) : Prop where
  budget : PastBudget s.a R (μ/4) c.H c.T C u.oldRate
    (s.trialU R) (s.trialS R) (s.trialH R) K (width K)
  clearance : ∀ M : ℕ, Clearance c.H c.T (1/2000) s.d u.ψ c.v
    (fun j : support M => Waits.freq R s.a j.val.1)
    (fun j => Waits.cutoff (μ/4) (s.trialS R) j.val.1)
  jump : 2 * |(1+b.Z)*u.oldRate| * Stage.amplitude s.a (μ/4) (width K) *
    total s.a R (s.trialU R) (s.trialH R) ≤ 1
  small : 2*(μ/4) ≤ R
  gap : 4*(4+2*(sourceGap u.oldRate c.H)+2*(2*c.H)) ≤ R

theorem Plan.past (u : Plan b μ K z) (C : ℝ) : ∀ᶠ R in atTop, u.Past C R := by
  have hα := div_pos u.band.positive (show (0:ℝ)<4 by norm_num)
  have hH := (zero_lt_one.trans c.large).le
  filter_upwards [pastBudget_eventually s.trial_family hα c.H c.T C u.oldRate K (width K),
    eventual_clearance s.trial_family hα hH c.time.le c.aperture.margin
      u.fits.uniform.radius.pos c.aperture.speed (1/2000),
    s.trial_family.packet_jump_small (μ/4) b.Z u.oldRate (width K),
    eventually_ge_atTop (2*(μ/4)),
    eventually_ge_atTop (4*(4+2*(sourceGap u.oldRate c.H)+2*(2*c.H)))]
    with R hb hc hj hs hg
  exact ⟨hb,hc,hj,hs,hg⟩

theorem ClockBounds.ratio (c : ClockBounds s) : s.A ≤ c.H :=
  (le_self_pow₀ s.cap (by norm_num : 2 ≠ 0)).trans c.limits.upper

end Damping.Clusters.Certified
