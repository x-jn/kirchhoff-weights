module

public import Damping.TerminalFamilyFourier

@[expose] public section

/-!
# Additional weights on the same physical data

A weight may be tested after constructing the trajectory. No regularity
of the damping law enters the comparison with arbitrary long waits.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Kirchhoff.Cascade Damping.String Filter Set
open scoped Topology

variable {R a L A μ C : ℝ} {u₀ u₁ φ I : ℝ → ℝ} {H : ℕ → ℝ} {ω : Label → ℕ}

theorem FrequencyData.weights (h : FrequencyData ω R a L A μ C H u₀ u₁)
    (hR : 0 < R) (ha : 1 < a) (hA : 0 < A) (hμ : 0 < μ)
    (hI : Tendsto I atTop (𝓝 0))
    (hH : ∀ j : ℕ, Real.log (Waits.freq R a j) ^ 2 ≤ H j)
    (hφ : ∀ l : ℕ, 1 ≤ l → ∀ n : ℝ, 1 ≤ n → n ≤ A * Waits.freq R a l →
      φ n ≤ Real.sqrt (I (Waits.freq R a l)) * H (l - 1)) :
    AllWeights φ (sineCoefficient u₀) (sineCoefficient u₁) := by
  refine Sparse.summable (ω := fun l d => ω (l,d)) (C := C) Letter.F
    hR ha hA hμ hI hH hφ (fun l d => (h.location (l,d)).2) ?_ (fun l d => h.estimate (l,d))
  intro n _ hn
  apply h.outside
  rintro ⟨⟨l,d⟩,he⟩
  exact hn ⟨l,d,he.symm⟩

theorem data_of_sineCoefficient (hw : AllWeights φ (sineCoefficient u₀) (sineCoefficient u₁)) :
    Weights.AllData φ u₀ u₁ := by
  intro Θ q hΘ hq
  simpa only [sineCoefficient_succ,freq_cast] using
    (summable_nat_add_iff 1).mpr (hw Θ hΘ q hq)

/-- Reinterpret a solution at another weight without changing any of
the initial, dynamical or terminal quantities. -/
theorem with_data {ψ g : ℝ → ℝ} {T c : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : PhysicalSingularity g ψ T c u)
    (hw : AllWeights φ (sineCoefficient (u 0)) (sineCoefficient (velocity u 0))) :
    PhysicalSingularity g φ T c u :=
  ⟨hu.time_pos,hu.mass_pos,data_of_sineCoefficient hw,hu.equation,hu.domains,
    hu.smoothDamping,hu.loss,hu.lifetime,hu.escape,hu.noTrace,hu.blowup⟩

end Damping.Terminal
