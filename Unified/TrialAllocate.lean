module

public import Unified.TrialPlan

@[expose] public section

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

/- Choose one set of constants before taking the large scale limit. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem BandChoice.allocate (h : BandChoice b μ K z) :
    ∃ u : Plan b μ K z, ∀ᶠ R : ℝ in atTop, u.AtScale R := by
  have hr := c.calibrated.room
  have hg := zero_lt_one.trans s.grows
  obtain ⟨δ,η,hδ,hη,hδs,hη1,htimer⟩ :=
    Forecast.Native.timer hr s.grows.le (by norm_num) (by norm_num) h.small.le c.aperture.width
  obtain ⟨κ,C,hprim⟩ := Loss.choose_primary s.a c.H c.T c.m c.v b.Z s.J η hr.bound.le hη hη1
  obtain ⟨hr',ε,hε,hunit,hamp,hboost,ht⟩ :=
    Sparse.calibrated_budgets c.calibrated b.constants h.positive c.aperture.width
  obtain ⟨r,⟨hr₀,hr₁,hwin⟩,hr₂⟩ :=
    (hr'.and ((ge_mem_nhds s.radius).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨κₜ,hκₜ,htiny,htransfer⟩ := ht.exists
  obtain ⟨D,hD,θ,hθ,hs⟩ := h.chosen.radii h.positive h.small.le c.time c.large
    c.aperture.width c.aperture.speed (le_refl (1:ℝ))
  obtain ⟨J,hJ,hset⟩ := hs κ.leading κ.leading_nonneg b.drift (le_max_left ..)
  obtain ⟨ψ,hψ,hs'⟩ := hset.exists
  obtain ⟨ν,⟨_,radii,hfit,hw⟩,hin⟩ :=
    (hs'.and ((ge_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨levels,hsup,hphase⟩ := h.chosen.known h.positive b.measured b.large b.mark b.square h.width
  obtain ⟨α₀,ξ,hα₀,hξ,hsmall,hknown⟩ :=
    hphase θ (min (ν/2) δ) hθ (lt_min (half_pos hfit.budget.inside) hδ)
  obtain ⟨j,q,hsec⟩ := hprim.choose_secondary μ J s.J (max s.A s.L) levels.G levels.c
    (Transfer.pastConst (2*b.Z) s.a s.L⁻¹) 0 K hg h.positive hJ.le hsup.gap
  have hj := hsec.active
  subst J
  let Z := max 0 (stepCost s.a b.Z (max s.A s.L) (q.C*q.F)
    (Sparse.periodCost c.J b.Y (Bootstrap.coarse s.a μ κ.leading D q.J s.J)
      (energyCap s.a κ.leading μ + 1)) K)
  let u : Plan b μ K z :=
    ⟨h,C,η,δ,r,ε,κₜ,κ,j,q,levels,θ,α₀,ξ,D,ψ,ν,Z,radii,hprim,hsec,hfit,hD,hθ,hα₀,hξ,
     (le_min_iff.mp hsmall).1,(le_min_iff.mp hsmall).2,hδs,hr₂,hin,hr₁,hwin,
     htiny,hunit,hamp,hboost,le_max_right ..⟩
  have hcost : 0 ≤ c.cost :=
    Bootstrap.costFactor_nonneg hg (by norm_num) (zero_le_one.trans s.cap) c.time.le _
  have hα := div_pos h.positive (show (0:ℝ)<4 by norm_num)
  refine ⟨u,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/s.δ),
    hw q rfl κₜ hκₜ,hknown Z c.cost q (le_max_left ..) hcost,htimer 1 zero_le_one,s.trial_growth,
    htransfer s.trial_family (max s.A s.L) (Weights.Phase.width K),
    κ.threshold j s.trial_family hα K (Weights.Phase.width K) μ,c.boxes h.chosen] with R hR hs₀ hw' hk ht' hg' hb he hf
  have hs₁ : 1 / R ≤ s.δ := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hR),mul_comm]
    exact (div_le_iff₀ hr.positive).mp hs₀
  exact ⟨hR,hs₁,hw',hk,ht',hg',hb.2,he.1,he.2,hb.1,hf⟩

end Damping.Clusters.Certified
