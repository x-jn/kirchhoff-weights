module

public import Unified.StageSchedule

@[expose] public section

/-!
# An arbitrary family of waiting times

The convergence threshold here can depend on all three arrays. No
monotonicity of the damping law is used in the finite cascade.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Filter

structure WaitFamily (a A θ : ℝ) (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ) : Prop
    extends Family a V S H where
  nonneg : ∀ x ≥ 0, 0 ≤ g x
  positive : 0 < θ
  exponent : θ < 1
  short : ∀ᶠ R in atTop, ∀ j, S R (j+1) ≤ a^θ * S R j
  majorant : ∀ᶠ R in atTop, ∀ (j : ℕ) (x : ℝ), 0 ≤ x →
    x ≤ A * Damping.Waits.freq R a j → 1 + g x ≤ V R j

end Kirchhoff.Unified.Stage
