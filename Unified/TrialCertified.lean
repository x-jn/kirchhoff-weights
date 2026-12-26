module

public import Damping.SpectralCertified
public import Unified.TrialRadii
public import Unified.SelectPatches

@[expose] public section

/-! # Instantiating the analytic constants on the chosen four connections -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Certificate (allRows)
open Kirchhoff.Slow.Chain.Pattern (linkSign_low)
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.CutReference
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

theorem low_sign (s : Certified γ φ) (j : Fin 4) (d : Bool) :
    EdgeTypes.signs s.P j d 0 = 1 := by
  change (s.P j).v d 0 = 1
  rw [s.links]
  exact linkSign_low ..

theorem Selected.factor_inside (h : s.Selected μ K z) (j : ℕ) :
    Profile.factors (factors z) j ∈ closedBall (1 : Profile.Quad) s.δ := by
  have hδ := s.room.toSectionRoom.toJointRoom.toRoom.positive
  exact Select.factor_ball hδ.le h.chosen.box_mem
    (s.interval.trans (closedBall_subset_closedBall (s.small.le.trans (half_le_self hδ.le)))) j

abbrev trialU (s : Certified γ φ) (R : ℝ) := Waits.ups γ R s.a s.A
abbrev trialS (s : Certified γ φ) (R : ℝ) := Waits.short γ R s.a s.A
abbrev trialH (s : Certified γ φ) (R : ℝ) :=
  Waits.long γ φ (Waits.tail γ φ) R s.a s.A s.k

theorem trial_family (s : Certified γ φ) : Stage.Family s.a s.trialU s.trialS s.trialH :=
  Stage.Family.of_admissible s.grows s.schedule

theorem trial_growth (s : Certified γ φ) :
    ∀ᶠ R in atTop, ∀ j, s.trialS R (j+1) ≤ s.a^s.θ * s.trialS R j :=
  s.schedule.1.mono fun _ h j => (h.1 j).2.2.2.2.1

theorem trial_double (s : Certified γ φ) :
    ∀ᶠ R in atTop, ∀ j, s.trialS R (j+1) ≤ 2 * s.trialS R j :=
  Sparse.eventual_short_growth s.grows s.upper.le s.exponent s.schedule

variable {H T d v K₀ : ℝ}

set_option maxRecDepth 4096 in
theorem Selected.radii (h : s.Selected μ K z) (hμ : 0 < μ) (hu : μ ≤ s.δ)
    (ht : 0 < T) (hH : 1 < H) (hd : 0 < d) (hv : 0 < v) (hK : 1 ≤ K₀) :
    ∃ D ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∃ J > (0:ℝ),
      ∀ᶠ ψ in 𝓝[>] (0:ℝ), 0 < ψ ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ≤ s.δ ∧
        ∃ r : Radii, r.Fits s.P (factors z) s.frame μ s.J s.d H T d v K₀ ψ D H₀ Λ J ν ∧
          ∀ (q : Passive.Constants), q.J = J → ∀ κₜ > 0,
          ∀ᶠ R : ℝ in atTop, r.Works s.X (factors z) s.frame R μ s.A T ν D s.J Λ
            κₜ H₀ κ ψ q K (Weights.Phase.width K) (s.trialU R) (s.trialS R) (s.trialH R) := by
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
    hw q he K (Weights.Phase.width K) κₜ hk s.trial_family s.trial_double⟩

end Damping.Clusters.Certified
