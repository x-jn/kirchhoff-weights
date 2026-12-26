module

public import Damping.SpectralPrefix
public import Unified.JoinTail

@[expose] public section

/-!
# Finite construction needed for a relatively dense spectrum

The cap and the offset define a single family of waits before the
initial scale is sent to infinity. Cofinal scales suffice. All prefix
lengths use the same windows, reference frequencies and energy budget.
The upper bound on the total time and the positive lower duration of
each fixed edge may depend on the chosen scale.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Set Filter Kirchhoff.Cascade
open Damping.Waits (freq Admissible short long tail ups)
open Kirchhoff.Unified
open Kirchhoff.Unified.Join (envelope)

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exactly the finite estimates at one scale. No relation between
the different prefixes at positive times is assumed. -/
def PrefixFamily {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ}
    {c r : Label → ℝ} (F : Narrow Label U ω γ c r) {β : ℝ} (hβ : β ≤ 1)
    (E δ : ℝ) (b : Label → ℝ) (L : ℕ → ℝ) : Prop :=
  ∃ d : Label → ℝ, ∃ hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i),
    ∃ B : ℝ, ∃ ℓ : ℕ → ℝ, (∀ j, 0 < ℓ j) ∧
    ∃ P : ∀ n, F.Prefix hβ hd E δ B ℓ b (4*(n+1)),
      ∃ C : ℝ, 0 ≤ C ∧ ∃ μ : ℝ, 0 < μ ∧ Narrow.Prefix.Prepared P C μ L

/-- The remaining finite dynamical assertion, parametrized by the
selected target array and a multiplier model. -/
def FiniteConstruction (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ)
    (γ φ : ℝ → ℝ) (a : ℝ) (K : ℕ) (Ω₀ : Label → ℝ) : Prop :=
  ∀ M θ : ℝ, ∀ k : ℕ, 1 ≤ M → 0 < θ → θ < 1 →
    MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) →
    1 ≤ k → M ≤ a ^ (k-1) → Admissible γ φ a M θ k →
    ∀ C₀ : ℝ, 0 < C₀ →
    ∃ α C β E D : ℝ, 0 < α ∧ 0 ≤ C ∧ 0 < β ∧ ∃ hβ : β ≤ 1,
    0 < E ∧ ∃ᶠ R : ℝ in atTop,
      let S := short γ R a M
      let W := long γ φ (tail γ φ) R a M k
      let V := ups γ R a M
      let r := fun i : Label => freq R a i.1
      Stage.Ready a R α V S W K →
      ∀ c : Label → ℝ, (∀ i, |c i - R * Ω₀ i| ≤ C₀) →
        ∀ F : Narrow Label U ω γ c r,
          (∀ i, F.windows.hi i ≤ M * freq R a i.1) →
          (∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4)) →
          PrefixFamily F hβ E (D * Stage.total a R V W) (envelope C α S) W

end Damping.Clusters
