module

public import Damping.SpectralPacketEnergy
public import Weights.ClusterForecastJump
public import Unified.PacketBandsPrefix
public import Unified.BootstrapScale

@[expose] public section

/-!
# Uniform source bounds at all marked sections

The empty retained set reads the exact energy at the section.
Its distance from the actual two active parameters is controlled by
the passive packets, including the deviations of the active centres.
The energy error is bounded by the sum of the actual period losses.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast.Packet (retainedPoint initial_point)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (stage_parameter_scale)
open Filter Finset

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M} {g : PacketScale.PastData d K M}

open Metric
open Forecast.Packet (shiftCost family_shift shiftCost_one)
open Waits (cutoff)

structure Plan.SourceAt (u : Plan b μ K z) (η R : ℝ) : Prop where
  cut : ∀ j, cutoff (μ/4) (s.trialS R) j ≤ min 1 (η/2)
  shift : ∀ M, shiftCost (1/2000) (2*c.H) *
    (∑ j : support M, cutoff (μ/4) (s.trialS R) j.val.1) ≤ 1
  loss : c.packetCost * (Stage.count (width K) * total s.a R (s.trialU R) (s.trialH R)) ≤ η/2
  recent : ∀ j, cutoff (μ/4) (s.trialS R) j ^ ((1:ℝ)/4) ≤ Bootstrap.allowance s.J 1

theorem Plan.source_at (u : Plan b μ K z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, u.SourceAt η R := by
  have hα := div_pos u.band.positive (show (0:ℝ)<4 by norm_num)
  have h := (s.trial_family.total_tendsto.const_mul (Stage.count (width K))).const_mul
    c.packetCost
  rw [mul_zero,mul_zero] at h
  have hH := zero_lt_one.trans c.large
  have hJ := c.calibrated.room.bound.le
  filter_upwards [s.trial_family.absorb hα 0 one_pos zero_le_one (lt_min one_pos (half_pos hη)),
    family_shift s.trial_family hα (zero_le_one.trans
      (shiftCost_one (1/2000) (show 0 ≤ 2*c.H by positivity))),
    h.eventually_le_const (half_pos hη),
    s.trial_family.absorb hα 0 (show (0:ℝ) < 1/4 by norm_num) zero_le_one
      (Bootstrap.allowance_pos hJ zero_le_one)] with R hcut hsum hloss hsmall
  refine ⟨?_,fun M => hsum (support M),hloss,?_⟩
  · simpa only [pow_zero,one_mul,Real.rpow_one] using hcut
  simpa only [pow_zero,one_mul] using hsmall

local notation "V₁" => s.trialU d.R

namespace PacketShot.Valid
variable {η : ℝ}

theorem own_loss (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (i : ℕ) (hi : i < x.cl.N) :
    0 ≤ x.g.cost x.path x.κ i ∧ x.g.cost x.path x.κ i ≤
      c.packetCost * Stage.radius s.a d.R V₁ x.cl.short x.cl.long x.cl.out i := by
  have hready : Ready s.a d.R (μ/4) V₁ x.cl.short x.cl.long K := by
    rw [x.short,x.long]
    exact hw.budget.ready
  exact h.agreement.one_loss (h.trials.scale x.t) (h.trials.window x.t)
    h.trials.ceiling hi (stage_parameter_scale d.F PacketScale.beta_one d.inside
      hready s.cap c.ratio d.readings.cap d.readings.active (support M) x.cl.out i)

theorem energy_drift (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (he : ∀ j, e j ≤ width K) (hr : u.SourceAt η d.R)
    (i : ℕ) (hi : i ≤ x.cl.N) : |x.cl.energyAt x.path i - 1001/2000| ≤ η/2 := by
  have hb (j : ℕ) (hj : j < i) :
      |x.g.cost x.path x.κ j| ≤
        c.packetCost * Stage.radius s.a d.R V₁ x.cl.short x.cl.long x.cl.out j := by
    obtain ⟨h₀,h₁⟩ := h.own_loss hw j (hj.trans_le hi)
    rwa [abs_of_nonneg h₀]
  have hsum := (abs_sum_le_sum_abs _ (range i)).trans
    (sum_le_sum (s := range i) fun j hj => hb j (mem_range.mp hj))
  rw [← mul_sum] at hsum
  have hcap := x.schedule.sum_radius (h.allowed he) i
  rw [x.long] at hsum hcap
  rw [h.energy_update i hi,Extension.update,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hcap c.packetCost_nonneg).trans hr.loss)

theorem small_path (h : x.Valid u B C e) : x.cl.Small (μ/4) x.path :=
  fun l i => (x.t.property.2.2.1.1 l i).trans (h.radius l i)

open Weights.Cluster (assemble energy energy_assemble Candidate reconstructed_centre centre)
open Forecast.Packet (view_jump view component)

set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
theorem source_near (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (he : ∀ j, e j ≤ width K) (hr : u.SourceAt η d.R)
    (j : Fin M) (i : x.cl.Time j) :
    x.g.sourceParams x.path x.κ j i ∈ closedBall (1/2000,1001/2000) η := by
  let t := x.cl.stamp j i
  let f := d.forecast K 0
  have hzero : f.old = ∅ := (d.forecast_frame K 0).old.trans (Forecast.old_zero K)
  have hready : Ready s.a d.R (μ/4) V₁ x.cl.short x.cl.long K := by
    rw [x.short,x.long]
    exact hw.budget.ready
  have ht : t ≤ x.cl.N := x.cl.stamp_le j i
  have hae : x.g.arc x.path x.κ t 0 =
      assemble (x.g.point x.path x.κ t) (x.g.error x.path x.κ t) :=
    (x.cl.packetPath x.path x.κ).trajectory_initial x.g.elastic x.g.damping x.g.time
      (x.cl.marked x.g.start) x.g.θ t
  have hE : energy (fun l : support M => f.ν l.val) f.β
      (x.g.point x.path x.κ t) (x.g.error x.path x.κ t) = x.cl.energyAt x.path t := by
    rw [← energy_assemble,← hae]
    exact h.agreement.node_energy t ht
  have hc : ∀ l : support M,
      x.g.error x.path x.κ t l (centre d.points d.radius l.val) = 0 := by
    intro l
    rw [Clock.PacketSystem.error,Candidate.errors_eq]
    exact reconstructed_centre ..
  have hW := (cutoff_pos ..).le.trans (hr.cut 0)
  have hH := zero_lt_one.trans c.large
  have hdist : dist ((1/2000 : ℝ), x.cl.energyAt x.path t)
      (x.g.sourceParams x.path x.κ j i) ≤ min 1 (η/2) := by
    have hu : view f (Forecast.Packet.initial f (support M)
        (assemble (x.g.point x.path x.κ t) (x.g.error x.path x.κ t)) (x.cl.energyAt x.path t)) =
        (1/2000,x.cl.energyAt x.path t) := by
      simp [view,component,hzero,Forecast.values,Arcs.potential,Forecast.Packet.initial,
        show f.β = (1/2000 : ℝ) from rfl]
    rw [← hu]
    refine view_jump (ε := fun l : Label => cutoff (μ/4) x.cl.short l.1)
      (b := f) (A := Clock.packetActive j)
      (z := x.g.point x.path x.κ t) (h := x.g.error x.path x.κ t)
      (E := x.cl.energyAt x.path t) (W := min 1 (η/2)) (by simp [hzero]) (by simp [hzero])
      (fun l _ => ⟨(cutoff_pos ..).le,cutoff_le_one hready.toSchedule hready.alpha l.1⟩)
      ?_ hc (show 0 ≤ 2*c.H by positivity)
      (fun l _ => h.trials.terminal_central x.t h.agreement ht l)
      ?_ (by simp [hzero]) hW (min_le_left ..) ?_ hE ?_
    · intro l
      exact (h.trials.inside x.t t ht l).trans
        (Forecast.Packet.tolerance_square hready hw.budget.exponent _)
    · intro l hl
      exact x.g.passive_small x.κ h.matches_path h.small_path j i
        (j := l) (fun hu => hl (Clock.mem_packetActive.mpr hu))
    · intro l _ _
      rw [x.short]
      exact hr.cut l.1
    rw [x.short]
    exact hr.shift M
  apply mem_closedBall.mpr
  refine (dist_triangle _ ((1/2000 : ℝ), x.cl.energyAt x.path t) _).trans ?_
  rw [dist_comm]
  have hb : dist ((1/2000 : ℝ), x.cl.energyAt x.path t) (1/2000,1001/2000) ≤ η/2 := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq]
    exact max_le (hW.trans (min_le_right ..)) (h.energy_drift hw he hr t ht)
  exact (add_le_add (hdist.trans (min_le_right ..)) hb).trans_eq (add_halves _)

end PacketShot.Valid
end Damping.Clusters.Certified
