module

public import Unified.ForecastBox

@[expose] public section

/-!
# Modal box on the concrete waiting family

The offset in the waits and the bound on the displacement are fixed
before the lower cutoff on the common scale.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Factors Stage Filter Damping.Waits
open Weights.Coupled

theorem scheduled_boxes {σ : Type*} {p K k : ℕ} [NeZero p]
    {F : Cascade.PassiveRoute.Family σ} {z : Param p}
    {a f g lo hi B β θ D : ℝ} {γ φ : ℝ → ℝ}
    (h : Chosen F a f g lo hi K z)
    (hγ : ∀ x ≥ 0, 0 ≤ γ x) (hw : Admissible γ φ a B θ k)
    (hB : cap a g hi ≤ B) (hD : 0 ≤ D) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      (∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ M : ℕ, EdgeBox a R β B (reciprocal f lo) (max (B^2) β⁻¹) (ups γ R a B)
        (short γ R a B) (long γ φ (tail γ φ) R a B k) ω γ M := by
  have hu : ∀ᶠ R : ℝ in atTop, ∀ j x, 0 ≤ x → x ≤ B * Damping.Waits.freq R a j →
      1 + γ x ≤ ups γ R a B j :=
    hw.1.mono (fun _ hR j => (hR.1 j).2.2.2.2.2.2.2.1)
  filter_upwards [edge_boxes h (Family.of_admissible h.grows hw) hγ hu hB le_rfl hD]
    with R hR ω hω M
  exact hR ω hω _ _ hβ hβ' ((inv_le_iff_one_le_mul₀ hβ).mp
    (le_max_right _ _)) (le_max_left _ _) M

end Kirchhoff.Unified.Forecast
