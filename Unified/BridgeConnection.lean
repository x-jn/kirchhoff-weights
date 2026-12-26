module

public import Damping.SpectralPacketSplice
public import Unified.PacketSampleData
public import Unified.PacketSampleGap
public import Unified.PacketForecastStepPlan
public import Weights.ClusterForecastConnection

@[expose] public section

/-! # From the signed center table to the normalized physical period -/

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

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase (outgoing PreparedBands)


open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Unified.Select (connectionPeriod)

local notation "last₀" => Fin.last M
local notation "w₀" => cl.trialWeight s.a d.R (μ/4) V₁ K

theorem PastData.proposed (g : PastData d K M)
    {n : ℕ} (h : cl.out M = n) (i : cl.Time last₀) :
    g.model cl last₀ i = d.proposal K M g.state n (i.val+(n:ℤ)).toNat := by
  rw [g.model_last,cl.stamp_eq]
  change d.proposal K M g.state (cl.out M)
    (cl.center M + (i.val+(cl.out M:ℤ)).toNat - cl.center M) = _
  rw [h,Nat.add_sub_cancel_left]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 560000 in
theorem AtPlan.connection (h : d.AtPlan u B C) (hpast : u.Past C d.R)
    (hcost : u.SampleAt d.R)
    (hp : Allowed S₁ H₁ (width K) cl.out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ cl.out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall anchor (u.ν/2))
    (hd : EdgeDrift model (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    (hτ : cl.Centers s.P b₁ s.frame τ)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (q : (sys).Trials (fun x : (box₀).box => x.val) stop L₁ c.H B C)
    (ht : (sys).Stops (fun x : (box₀).box => x.val) τ (fun _ => c.d) (fun _ => c.v) stop)
    (x : (box₀).box)
    (hshift : ∀ e (i : cl.Time e), dist (model e i) ((sys).sourceParams x.val (stop x) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ cl.out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (i i' : cl.Time last₀) (hi : i'.val = i.val+1) :
    let j := cl.stamp last₀ i
    let p₀ := connectionPeriod s.X d.ω d.R M (model last₀ i) i.val
    Period.Valid b.Z p₀ ∧ Period.Close p₀ ((sys).phasePeriod x.val (stop x) j)
      (Sparse.periodCost c.J c.sampleGain (Bootstrap.coarse s.a μ u.κ.leading u.D u.q.J s.J)
        (Stage.energyCap s.a u.κ.leading μ+1) * w₀ j) := by
  obtain ⟨w₁,hY,hparams,_⟩ := h.hw.sample_table («sys» := sys) hcost hp hcl
    hm hin hd x (stop x) hshift
  have hS : cl.short = S₁ := congrArg Clock.short hcl
  have hH : cl.long = H₁ := congrArg Clock.long hcl
  have hc := h.sample_close (t := w₁) (hN := hN) (hs := hs)
    (f := fun x : (box₀).box => x.val) (κ := stop) hpast hS hH hτ q ht x
    (cl.matches_box cl.trial_anchored x) (cl.small_box x (fun _ _ => rfl)) hY hparams
  have hg := h.sample_gap (t := w₁) (hN := hN) (hs := hs) hp hcl hm hin hd x
    (stop x) hshift hY hparams
  have hr := u.inner.trans u.outer
  have hD := (zero_le_one.trans u.accuracy).trans
    (Bootstrap.coarse_ge (zero_lt_one.trans s.grows) u.band.positive u.κ.leading_nonneg
      u.q.hJ c.calibrated.room.bound.le u.D)
  refine Sparse.packet_connection_at_last (s := w₁) (K := K) (α := μ/4)
    hc c.sampleGain_nonneg c.calibrated b.visits (closedBall_subset_closedBall hr)
    u.band.chosen.factor_inside hs h.hw.phase.setup.fpos h.hw.phase.setup.ordered
    (fun j => (h.hω j).trans c.calibrated.one) (h.hw.phase.setup.quad d.ω h.hω M)
    hD hi (hg last₀ i) (closedBall_subset_closedBall
      ((half_le_self u.fits.budget.inside.le).trans hr) (hin _ _)) ?_
  rw [hparams]
  have hh := hshift last₀ i
  rw [← hS,← hH] at hh
  exact hh

end PacketScale
end Damping.Clusters.Certified
