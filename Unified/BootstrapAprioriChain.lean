module

public import Unified.BootstrapApriori
public import Unified.TrialBandBounds

@[expose] public section

/-!
# The a priori estimate on the selected chain

The scalar test level belongs to the fixed selection. Once the
larger initial constant is specified we take one threshold for
the prescribed waiting family. It is uniform over the frequency
box, all excess waits and all positive stage counts.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Filter

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

/-- There is no correction or cost of appending a segment when
estimating a single orbit. -/
private def zeroCharges : Passive.Constants :=
  ⟨1,1,1,0,0,0,0,0,0,0,0,0,0,le_rfl,zero_lt_one,zero_lt_one,le_rfl,le_rfl,
    le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

def UniformEstimate (c : ClockBounds s) (μ : ℝ) (K : ℕ) (z : Param p)
    (C level : ℝ) : Prop :=
  ∀ D ≥ C, ∃ R₀ > (0:ℝ), ∀ R ≥ R₀, ∀ ω : Label → ℝ,
    (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
    ∀ e : ℕ → ℕ, (∀ j, e j ≤ width K) → ∀ M : ℕ,
      let cl : Clock Bool p (M+1) :=
        ⟨tags (signs s.P),s.trialS R,s.trialH R,Weights.Phase.outgoing (s.trialS R) (s.trialH R) e⟩
      Bootstrap.Apriori cl s.X (factors z) s.frame R (μ/4) c.d D C (s.trialU R) K e level ω γ

set_option maxRecDepth 4096 in
theorem BandChoice.a_priori (h : BandChoice b μ K z) :
    ∃ C ≥ (1:ℝ), ∃ level : ℝ, 0 < level ∧ level < 1 ∧ UniformEstimate c μ K z C level := by
  obtain ⟨_,_,_,hcuts,_⟩ := h.chosen
  obtain ⟨C,hC,κ,hκ,hi⟩ := Bootstrap.a_priori s.grows h.positive h.small.le s.frame
    s.low_sign h.chosen.factor_inside hcuts (c.ideal h.chosen) c.aperture c.calibrated
    (lt_trans (by norm_num) c.large) (lt_trans (by norm_num) c.large) (zero_le_one.trans s.cap)
  obtain ⟨l,hl,hphase⟩ := h.chosen.known h.positive b.measured b.large b.mark b.square h.width
  obtain ⟨σ,η,hσ,hη,_,hk⟩ := hphase κ 1 hκ zero_lt_one
  have hi' := hi K h.large (prepared h.chosen.chosen) σ η hσ hη 1 s.A s.L
    c.calibrated.one s.trial_family
  refine ⟨C,hC,l.η,hl.margin,hl.small,?_⟩
  intro D hD
  obtain ⟨R₀,ht⟩ := eventually_atTop.1 ((hi' D hD).and
    ((hk 0 0 zeroCharges le_rfl le_rfl).and ((c.boxes h.chosen).and s.trial_family.schedules)))
  refine ⟨max R₀ 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro R hR ω hω e he M
  obtain ⟨hest,hknown,hbox,hs⟩ := ht R ((le_max_left ..).trans hR)
  exact hest hs.one l κ μ 0 b.Z b.N 0 zeroCharges s.δ s.J γ hκ.le le_rfl le_rfl
    hknown ω s.L (hbox ω hω) hω e he M

open scoped Topology

/-- Selection directly from the damping and weight hypotheses. -/
theorem exists_uniform_estimate (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) :
    ∃ s : Certified γ φ, ∃ c : ClockBounds s, ∃ b : BandBounds c,
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p, BandChoice b μ K z ∧
      ∃ C ≥ (1:ℝ), ∃ level : ℝ, 0 < level ∧ level < 1 ∧ UniformEstimate c μ K z C level := by
  obtain ⟨s,hs⟩ := exists_available hγ hφ hfin
  obtain ⟨c⟩ := clock_bounds s
  obtain ⟨b⟩ := band_bounds c
  refine ⟨s,c,b,?_⟩
  filter_upwards [b.choices hs] with μ hμ
  filter_upwards [hμ] with K hK
  intro p hp hsize
  obtain ⟨z,hz⟩ := hK p hsize
  exact ⟨z,hz,hz.a_priori⟩

end Damping.Clusters.Certified
