module

public import Unified.BootstrapAprioriChain
public import Unified.Criterion

@[expose] public section

/-!
# Selection under the unified integral criterion

Both versions below use the same finite-dimensional statement and
the same order of choices. At zero damping the profile loses its
factor of 1 + γ and the error weight is identically one.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade.Factors Weights Weights.Coupled Damping.Clusters Damping.Clusters.Certified
open Filter Set MeasureTheory
open scoped Topology

def UniformEstimates (γ φ : ℝ → ℝ) : Prop :=
  ∃ s : Certified γ φ, ∃ c : ClockBounds s, ∃ b : BandBounds c,
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p, BandChoice b μ K z ∧
      ∃ C ≥ (1:ℝ), ∃ level : ℝ, 0 < level ∧ level < 1 ∧ UniformEstimate c μ K z C level

variable {γ φ : ℝ → ℝ}

theorem uniform_estimates (hg : Damping.RegularDamping γ) (hp : IsWeight φ)
    (hi : integral γ φ < ⊤) : UniformEstimates γ φ :=
  exists_uniform_estimate hg (weight_iff.mpr hp)
    (converges_iff_profile.mpr ((finite_iff hg hp).mp hi))

theorem uniform_estimates_zero (hp : IsWeight φ)
    (hi : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x ^ 2)) < ⊤) :
    UniformEstimates (fun _ => 0) φ :=
  uniform_estimates zero_regular hp (by rwa [zero_formula])

theorem trialU_zero (s : Certified (fun _ => 0) φ) (R : ℝ) :
    s.trialU R = 1 := by
  funext j
  simp [trialU, Damping.Waits.ups]

end Kirchhoff.Threshold
