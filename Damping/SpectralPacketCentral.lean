module

public import Unified.PacketBandsScale
public import Damping.SpectralCertifiedDynamics

@[expose] public section

/-!
# Passing from the fixed finite spectra to the prescribed grid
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

theorem band_bounds_above (c : ClockBounds s) (Z₀ : ℝ → ℝ → ℝ) :
    ∃ b : BandBounds c, Z₀ b.Y b.N ≤ b.Z := by
  obtain ⟨N,hN,hm⟩ := s.measured.exists
  have hr := c.calibrated.room
  have hs := s.small.le.trans (half_le_self hr.positive.le)
  obtain ⟨Y,hY,hg⟩ :=
    (Sparse.selected_guides c.calibrated hs s.interval s.long s.matching).exists
  obtain ⟨Z,⟨hc,hz⟩,hvis,hZ,hsq,hceil,ht,hz₀⟩ :=
    (hY.and ((Sparse.visit_caps hr).and ((eventually_ge_atTop (Real.exp 1)).and
      ((eventually_ge_atTop (N^2)).and ((eventually_ge_atTop (Arcs.ceiling c.H)).and
        ((eventually_ge_atTop c.T).and (eventually_ge_atTop (Z₀ Y N)))))))).exists
  refine ⟨⟨Y,N,Z,hN,hm,hZ,hsq,hceil,ht,hc,hz,hvis,?_⟩,hz₀⟩
  intro μ K p hp z h
  exact hg K μ p z h.chosen h.1.ready.1

open MeasureTheory
open Kirchhoff.Weights.Cluster (eventual_frequency_budget)

variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {u : Plan b μ K z}

/-- At a fixed plan the finite construction can impose any further
eventual conditions before the scale and the spectral points are chosen. -/
def Plan.Realizes (u : Plan b μ K z) (U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) : Prop :=
  ∃ B C : ℝ, 1/2000 + c.H + 1 ≤ B ∧ c.T ≤ B ∧ s.A+4 ≤ C ∧ 2*c.H ≤ C ∧
    ∀ᶠ R : ℝ in atTop, ∀ d : PacketScale s U ω, d.R = R → ∀ hd : d.AtPlan u B C,
      CentralFamily (width K) b.Z⁻¹ (1001/2000) (μ/4) hd.budget.ready.toSchedule d.F
        PacketScale.beta_pos PacketScale.beta_one c.time.le

set_option maxRecDepth 4096 in
theorem Plan.Realizes.central (h : u.Realizes U ω) (hw : ∀ᶠ R : ℝ in atTop, u.AtScale R) :
    CentralAt U ω γ φ s.a s.A s.L s.k K (Ω s.a 1 (18/5) (factors z)) (1/4) := by
  obtain ⟨B,C,hB,hT,hA,hH,hm⟩ := h
  have hα := div_pos u.band.positive (show (0:ℝ)<4 by norm_num)
  have ht := inv_pos.mpr ((Real.exp_pos _).trans_le b.large)
  have hb := eventual_frequency_budget s.trial_family hα (zero_lt_one.trans c.large).le
    s.A c.T B C K (width K)
  refine ⟨μ/4,1/2000,1001/2000,b.Z⁻¹,c.T,width K,hα,PacketScale.beta_pos,
    PacketScale.beta_one,by norm_num,ht,c.time.le,?_⟩
  refine ((hm.and (hw.and hb)).frequently).mono ?_
  intro R hR S W Z r hs cent hc F hF
  let d : PacketScale s U ω := ⟨R,cent,cent,F,F.centre_mem,hF⟩
  have hd : d.AtPlan u B C := ⟨hR.2.1,fun i => (hc i).trans (by norm_num),
    hR.2.2,hB,hT,hA,hH⟩
  exact hR.1 d rfl hd

end Damping.Clusters.Certified
