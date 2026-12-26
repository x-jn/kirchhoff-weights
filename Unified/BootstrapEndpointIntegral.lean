module

public import Unified.BootstrapEndpointApriori
public import Unified.BootstrapAprioriIntegral

@[expose] public section

/-!
# A priori bounds for the prescribed family of closed arcs

There is a single lower bound for the scale after the family and
the coarse constant are fixed. Only the actual energy at the initial
section and the oriented endpoints enter the estimate.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade Cascade.Factors Cascade.EdgeTypes Weights Weights.Coupled Weights.Phase
open Unified.Stage Unified.Stage.Restore Damping.Clusters Damping.Clusters.Certified
open Filter Set MeasureTheory
open scoped Topology

variable {γ φ : ℝ → ℝ}

def ClosedEstimates (γ φ : ℝ → ℝ) : Prop :=
  ∃ s : Certified γ φ, ∃ c : ClockBounds s, ∃ b : BandBounds c,
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p, BandChoice b μ K z ∧
      ∃ C ≥ (1:ℝ), ∃ level : ℝ, 0 < level ∧ level < 1 ∧
      ∀ D ≥ C, ∃ R₀ > (0:ℝ), ∀ R ≥ R₀, ∀ ω : Label → ℝ,
        (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
        ∀ e : ℕ → ℕ, (∀ j, e j ≤ width K) → ∀ M : ℕ,
          let cl : Clock Bool p (M+1) :=
            ⟨tags (signs s.P),s.trialS R,s.trialH R,
              Weights.Phase.outgoing (s.trialS R) (s.trialH R) e⟩
          Bootstrap.ClosedApriori cl s.X (factors z) s.frame R (μ/4) c.d D C
            (s.trialU R) K e level ω γ

set_option maxRecDepth 4096 in
theorem UniformEstimates.closed (h : UniformEstimates γ φ) : ClosedEstimates γ φ := by
  obtain ⟨s,c,b,h⟩ := h
  refine ⟨s,c,b,?_⟩
  filter_upwards [h] with μ hμ
  filter_upwards [hμ] with K hK
  intro p hp hsize
  obtain ⟨z,hz,C,hC,l,hl,hu,he⟩ := hK p hsize
  refine ⟨z,hz,C,hC,l,hl,hu,?_⟩
  intro D hD
  obtain ⟨R₀,h₀,hest⟩ := he D hD
  obtain ⟨R₁,hbox⟩ := eventually_atTop.1 (c.boxes hz.chosen)
  refine ⟨max R₀ R₁,h₀.trans_le (le_max_left ..),?_⟩
  intro R hR ω hω e he M
  obtain ⟨hw,_,hd⟩ := (hbox R ((le_max_right ..).trans hR) ω hω).spectra (M+1)
  have hr := (le_max_left ..).trans hR
  exact (hest R hr ω hω e he M).closed (zero_lt_one.trans_le hC) hD
    (zero_lt_one.trans s.grows)
    (h₀.trans_le hr) (by norm_num) hw (fun i hi => (hd i hi).1)

theorem closed_estimates (hg : Damping.RegularDamping γ) (hp : IsWeight φ)
    (hi : integral γ φ < ⊤) : ClosedEstimates γ φ :=
  (uniform_estimates hg hp hi).closed

theorem closed_estimates_zero (hp : IsWeight φ)
    (hi : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) :
    ClosedEstimates (fun _ => 0) φ :=
  (uniform_estimates_zero hp hi).closed

end Kirchhoff.Threshold
