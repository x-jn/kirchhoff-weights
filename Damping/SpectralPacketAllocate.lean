module

public import Damping.SpectralPacketRates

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
theorem BandChoice.allocate_packet (h : BandChoice b μ K z) (req : PacketDemand) :
    ∃ u : Plan b μ K z, u.Rates req ∧ ∀ᶠ R : ℝ in atTop, u.AtScale R := by
  have hr := c.calibrated.room
  have hg := zero_lt_one.trans s.grows
  obtain ⟨δ,η,hδ,hη,hδs,hη1,htimer⟩ :=
    Forecast.Native.timer hr s.grows.le (by norm_num) (by norm_num) h.small.le c.aperture.width
  have hP := le_max_left s.J req.P₀
  obtain ⟨κ,C,hprim,_,hU,hT,hC⟩ :=
    Loss.choose_joint_primary s.a c.H c.T c.m c.v b.Z (max s.J req.P₀) η
      (max req.U₀ (PacketLoss.budget b.Z (req.size c))) req.C₀ (hr.bound.le.trans hP) hη hη1
  have hC₀ := zero_le_one.trans hprim.leading.gain
  have hbase : Loss.Primary κ s.a c.H c.T c.m c.v b.Z s.J η C :=
    ⟨⟨hprim.leading.gain,hr.bound.le,hη,hη1,
        (mul_le_mul_of_nonneg_left hP hC₀).trans hprim.leading.returns,
        hprim.leading.time,hprim.leading.speed⟩,
      hprim.gains,hprim.growth,hprim.amplitude,hprim.duration,hprim.scaled⟩
  obtain ⟨hr',ε,hε,hunit,hamp,hboost,ht⟩ :=
    Sparse.calibrated_budgets c.calibrated b.constants h.positive c.aperture.width
  obtain ⟨r,⟨hr₀,hr₁,hwin⟩,hr₂⟩ :=
    (hr'.and ((ge_mem_nhds s.radius).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨κₜ,hκₜ,htiny,htransfer⟩ := ht.exists
  let upper := if 0 < req.θ₁ then req.θ₁ else 1
  have hupper : 0 < upper := by
    unfold upper
    split
    · assumption
    exact one_pos
  obtain ⟨D,hD,hD₁,θ,hθ,hθ₁,hs⟩ := h.chosen.packet_radii h.positive h.small.le c.time c.large
    c.aperture.width c.aperture.speed (le_refl (1:ℝ)) req.D₁ upper hupper
  obtain ⟨J,hJ,hset⟩ := hs κ.leading κ.leading_nonneg b.drift (le_max_left ..)
  obtain ⟨ψ,hψ,hs'⟩ := hset.exists
  obtain ⟨ν,⟨_,radii,hfit,hpack,hw⟩,hin⟩ :=
    (hs'.and ((ge_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨levels,hsup,hphase⟩ := h.chosen.known h.positive b.measured b.large b.mark b.square h.width
  obtain ⟨α₀,ξ,hα₀,hξ,hsmall,hknown⟩ :=
    hphase θ (min (ν/2) δ) hθ (lt_min (half_pos hfit.budget.inside) hδ)
  let I := Weights.Cluster.oldRate (1/2000) c.H c.T (s.d/2) s.A c.v (energyCap s.a κ.leading μ) J
  let L := max 2 (max (max 1 (Passive.packetCost c.H c.T)*I) (req.extraL κ C D J))
  obtain ⟨j,q,hsec⟩ := hprim.choose_secondary μ J s.J (max s.A s.L) levels.G levels.c
    (Transfer.pastConst (2*b.Z) s.a s.L⁻¹) L K hg h.positive hJ.le hsup.gap
  have hj := hsec.active
  subst J
  have hs₁ : Loss.Secondary κ j q s.a c.H c.T c.m c.v s.J C μ q.J s.J
      (max s.A s.L) levels.G levels.c (Transfer.pastConst (2*b.Z) s.a s.L⁻¹) 0 K :=
    ⟨rfl,hsec.chart,hsec.endpoint,hsec.upper,hsec.lower,hsec.past,hsec.duration,hsec.reference,
      hsec.scale,j.hL,hsec.freq,hsec.loss,hsec.length,hsec.transfer,
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl j.J) hP)
        (le_refl (κ.radius s.a μ + 1))) hC₀).trans hsec.rate,
      hsec.constant,hsec.weight,hsec.price,hsec.gains⟩
  let Z₀ := max (req.extraZ κ C D j q) (Transfer.price s.a b.Z (max s.A s.L)
    ((1+b.Z)*I) ((1+b.Z)*req.newRate κ C D j q) K)
  let Z := max 0 (max Z₀ (stepCost s.a b.Z (max s.A s.L) (q.C*q.F)
    (Sparse.periodCost c.J b.Y (Bootstrap.coarse s.a μ κ.leading D q.J s.J)
      (energyCap s.a κ.leading μ + 1)) K))
  let u : Plan b μ K z :=
    ⟨h,C,η,δ,r,ε,κₜ,κ,j,q,levels,θ,α₀,ξ,D,ψ,ν,Z,radii,hbase,hs₁,hfit,hD,hθ,hα₀,hξ,
     (le_min_iff.mp hsmall).1,(le_min_iff.mp hsmall).2,hδs,hr₂,hin,hr₁,hwin,
     htiny,hunit,hamp,hboost,(le_max_right ..).trans (le_max_right ..)⟩
  have hcost : 0 ≤ c.cost :=
    Bootstrap.costFactor_nonneg hg (by norm_num) (zero_le_one.trans s.cap) c.time.le _
  have hα := div_pos h.positive (show (0:ℝ)<4 by norm_num)
  have hZ : Z₀ ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have hL : max (max 1 (Passive.packetCost c.H c.T)*I) (req.extraL κ C D q.J) ≤ j.L :=
    (le_max_right ..).trans hsec.test
  refine ⟨u,⟨⟨req.one c,hprim.duration,(le_max_right ..).trans hU⟩,
    (le_max_left ..).trans hU,hT,hC,hprim.leading,hsec.rate,(le_max_left ..).trans hsec.test,
    (le_max_left ..).trans hL,(le_max_right ..).trans hL,(le_max_right ..).trans hZ,
    (le_max_left ..).trans hZ,hD₁,(fun ht => hθ₁.trans_eq (show upper = req.θ₁ from ite_eq_left ht)),hpack⟩,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/s.δ),
    hw q rfl κₜ hκₜ,hknown Z c.cost q (le_max_left ..) hcost,htimer 1 zero_le_one,s.trial_growth,
    htransfer s.trial_family (max s.A s.L) (Weights.Phase.width K),
    κ.threshold j s.trial_family hα K (Weights.Phase.width K) μ,c.boxes h.chosen] with R hR hs₀ hw' hk ht' hg' hb he hf
  have hs₁ : 1 / R ≤ s.δ := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hR),mul_comm]
    exact (div_le_iff₀ hr.positive).mp hs₀
  exact ⟨hR,hs₁,hw',hk,ht',hg',hb.2,he.1,he.2,hb.1,hf⟩

end Damping.Clusters.Certified

