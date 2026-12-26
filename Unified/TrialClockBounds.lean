module

public import Unified.TrialCertified
public import Unified.TrialSpeed
public import Unified.StagePeriodicScale

@[expose] public section

/-!
# A clock shared by the actual and marked trajectories

The two gate speeds are controlled at once. The lower velocity used
in the loss estimate is also valid at every trial point. No choice
of a frequency array, a period, or a band occurs in these bounds.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.CutReference
open Kirchhoff.Unified Kirchhoff.Unified.Stage Forecast.Native
open Filter Metric
open Transfer.Modal (Calibrated)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ}

structure ClockBounds (s : Certified γ φ) where
  T : ℝ
  H : ℝ
  J : ℝ
  d : ℝ
  v : ℝ
  m : ℝ
  time : 0 < T
  large : 1 < H
  limits : RangeBounds s.a (18/5) (1/2000) (1001/2000) s.hi s.A H
  calibrated : Calibrated s.X s.δ s.J H T J
  aperture : Ideal.Aperture s.D₀ H T s.d d v (1*s.lo)
  floor : 0 < m
  sqrtBound : m ≤ s.d/2
  velocity : 3*v ≤ s.L⁻¹*m
  marks : ∀ j, ∀ q ∈ region s.a 1 (18/5) (1/2000) (1001/2000) s.δ j,
    m ≤ (s.m.state (vertex s.a 1 (18/5) j) q).2 0
  parameters : ∀ j, ∀ q ∈ region s.a 1 (18/5) (1/2000) (1001/2000) s.δ j,
    1 ≤ H*q.1.1 ∧ q.1.1 ≤ H ∧ q.1.2 ≤ H

theorem clock_bounds (s : Certified γ φ) : Nonempty (ClockBounds s) := by
  have hr := s.room.toSectionRoom.toJointRoom
  have hp := Select.marked_patches hr
  obtain ⟨m₀,hm₀,hv⟩ := hp.velocities
  have hg := s.box.pos
  have hl : 0 < (1:ℝ) * s.lo := mul_pos zero_lt_one hg
  have hδ := s.cuts.pos
  obtain ⟨T,ht,hd,_,hx⟩ :=
    (trial_ranges hr.toRoom (by norm_num) hl hδ s.hi s.A s.D₀).exists
  obtain ⟨H,⟨hu,_,hc⟩,hH,hpar⟩ :=
    (hx.and ((eventually_gt_atTop 1).and hp.parameters)).exists
  obtain ⟨J,hJ⟩ := hc.exists
  have hm := lt_min hm₀ (half_pos hδ)
  have hF : 0 < s.L := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨d,v,hw,hvv⟩ := joint_aperture hd hδ hl hF hm H
  exact ⟨⟨T,H,J,d,v,_,ht,hH,hu,hJ,hw,hm,min_le_right ..,hvv,
    fun j q hq => (min_le_left ..).trans (hv j q hq),hpar⟩⟩

variable {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

theorem ClockBounds.ideal (c : ClockBounds s) (h : s.Selected μ K z)
    (k : EdgeTypes.K p Bool) :
    Ideal.Bounds (EdgeSampling.base (1/2000) (1001/2000) s.a 1 (18/5) (factors z) k)
      c.H (1*s.lo) :=
  c.limits.ideal s.grows (by norm_num) (by norm_num) s.box.pos h.chosen.box_mem
    (by norm_num) k

theorem ClockBounds.boxes (c : ClockBounds s) (h : s.Selected μ K z) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      Sparse.FrequencyBox s.a R (1/2000) s.A s.L c.H ω γ (s.trialU R) (s.trialS R) (s.trialH R) :=
  (c.limits.frequencies (by norm_num) (by norm_num) s.windows).mono fun _ hR =>
    hR.2 p _ h.chosen.box_mem

end Damping.Clusters.Certified
