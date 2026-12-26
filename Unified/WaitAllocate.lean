module

public import Unified.WaitSession
public import Unified.WaitWindow
public import Unified.WaitKnown
public import Unified.WaitKnownChoice

@[expose] public section

/-! # Selection before the large-scale limit -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

variable {ϑ : ℝ} {g : ℝ → ℝ} {V S L : ℝ → ℕ → ℝ}

theorem eventual_double (w : Stage.WaitFamily s.a s.A ϑ g V S L) :
    ∀ᶠ R in atTop, ∀ j, S R (j+1) ≤ 2 * S R j := by
  have hd : s.a ^ ϑ ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le s.grows.le w.exponent.le).trans
      (by simpa using s.upper.le)
  filter_upwards [w.schedules,w.short] with R hR h j
  exact (h j).trans (mul_le_mul_of_nonneg_right hd (zero_le_one.trans (hR.Sle j)))

variable {H T d v K₀ : ℝ}

set_option maxRecDepth 4096 in
theorem Selected.radii_general (h : s.Selected μ K z)
    (w : Stage.WaitFamily s.a s.A ϑ g V S L) (hμ : 0 < μ) (hu : μ ≤ s.δ)
    (ht : 0 < T) (hH : 1 < H) (hd : 0 < d) (hv : 0 < v) (hK : 1 ≤ K₀) :
    ∃ D ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∃ J > (0:ℝ),
      ∀ᶠ ψ in 𝓝[>] (0:ℝ), 0 < ψ ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ≤ s.δ ∧
        ∃ r : Radii, r.Fits s.P (factors z) s.frame μ s.J s.d H T d v K₀ ψ D H₀ Λ J ν ∧
          ∀ (q : Passive.Constants), q.J = J → ∀ κₜ > 0,
          ∀ᶠ R : ℝ in atTop, r.Works s.X (factors z) s.frame R μ s.A T ν D s.J Λ
            κₜ H₀ κ ψ q K (Weights.Phase.width K) (V R) (S R) (L R) := by
  have hr := s.room.toSectionRoom.toJointRoom.toRoom
  have hb := h.factor_inside
  obtain ⟨_,_,_,hc,hi,_⟩ := h
  obtain ⟨D,hD,κ,hκ,hc'⟩ :=
    correction_radii s.grows hr hμ hu s.frame s.low_sign hb hc hi
      (zero_le_one.trans s.cap) ht.le (lt_trans (by norm_num) hH)
      (by norm_num) (lt_trans (by norm_num) hH) s.cuts.pos hv hd hK
  refine ⟨D,hD,κ,hκ,?_⟩
  intro H₀ h₀ Λ hΛ
  obtain ⟨J,hJ,hh⟩ := hc' H₀ h₀ Λ hΛ
  refine ⟨J,hJ,?_⟩
  filter_upwards [hh] with ψ hψ
  refine ⟨hψ.1,?_⟩
  filter_upwards [hψ.2] with ν hν
  obtain ⟨hle,r,hfits,hw⟩ := hν
  exact ⟨hle,r,hfits,fun q he κₜ hk =>
    hw q he K (Weights.Phase.width K) κₜ hk w.toFamily (eventual_double (s := s) w)⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem BandChoice.allocate_general (h : BandChoice b μ K z)
    (w : Stage.WaitFamily s.a s.A ϑ g V S L)
    (hwidth : Transfer.Width s.a s.L⁻¹ (max s.A s.L) b.Z (Real.exp (-s.δ)) ϑ (μ/4) K) :
    ∃ u : Plan b μ K z, ∀ᶠ R : ℝ in atTop, u.Row R ϑ g (V R) (S R) (L R) := by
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
  obtain ⟨D,hD,θ,hθ,hs⟩ := h.chosen.radii_general w h.positive h.small.le c.time c.large
    c.aperture.width c.aperture.speed (le_refl (1:ℝ))
  obtain ⟨J,hJ,hset⟩ := hs κ.leading κ.leading_nonneg b.drift (le_max_left ..)
  obtain ⟨ψ,hψ,hs'⟩ := hset.exists
  obtain ⟨ν,⟨_,radii,hfit,hw⟩,hin⟩ :=
    (hs'.and ((ge_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨levels,hsup,hphase⟩ := h.chosen.known_general w h.positive b.measured b.large b.mark b.square hwidth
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
    hw q rfl κₜ hκₜ,hknown Z c.cost q (le_max_left ..) hcost,htimer 1 zero_le_one,w.short,
    htransfer w.toFamily (max s.A s.L) (Weights.Phase.width K),
    κ.threshold j w.toFamily hα K (Weights.Phase.width K) μ,c.boxes_general h.chosen w] with R hR hs₀ hw' hk ht' hg' hb he hf
  have hs₁ : 1 / R ≤ s.δ := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hR),mul_comm]
    exact (div_le_iff₀ hr.positive).mp hs₀
  exact ⟨hR,hs₁,hw',hk,ht',hg',hb.2,he.1,he.2,hb.1,hf,w.exponent,hwidth⟩

end Damping.Clusters.Certified
