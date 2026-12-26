module

public import Weights.ClusterWindows
public import Damping.SpectralBudget

@[expose] public section

/-!
# Choosing the threshold before choosing the finite path
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Filter Kirchhoff.Cascade Damping.Clusters.Narrow
open Kirchhoff.Unified.Stage (total)
open scoped Topology

variable {a α H : ℝ}

theorem eventual_frequency_budget {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Unified.Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hH : 0 ≤ H)
    (M T B C : ℝ) (k J : ℕ) :
    ∀ᶠ R : ℝ in atTop, FrequencyBudget a R α M H T B C (𝒰 R) (𝒮 R) (ℋ R) k J := by
  have ht : Tendsto (fun R => 2 * B ^ 2 * (Unified.Stage.count J * total a R (𝒰 R) (ℋ R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (h.total_tendsto.const_mul (Unified.Stage.count J)).const_mul (2 * B ^ 2)
  filter_upwards [h.ready hα k,eventually_ge_atTop M,eventually_ge_atTop α,
    eventually_ge_atTop (14*C),ht.eventually_le_const zero_lt_one,edgeInitial h hα k hH T]
    with R h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩

end Kirchhoff.Weights.Cluster
