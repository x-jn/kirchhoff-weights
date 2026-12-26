module

public import Damping.TerminalData
public import Damping.Waits
public import Kirchhoff.Cascade.Bands

@[expose] public section

/-!
# Fixed-frequency estimates for arbitrary long waits

The label index `e i` represents the positive sine frequency `e i + 1`.
Both the support statement and the pointwise estimate concern the single
envelope attached to a family of finite approximations.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff.Cascade

def LabelBound {β E : ℝ} {g : ℝ → ℝ} (Q : Approximation β E g)
    (e : Label → ℕ) (R a L A μ C : ℝ) (H : ℕ → ℝ) : Prop :=
  Function.Injective e ∧
  (∀ i, (L/2) * Waits.freq R a i.1 ≤ Kirchhoff.freq (e i) ∧
    Kirchhoff.freq (e i) ≤ A * Waits.freq R a i.1) ∧
  (∀ n ∉ Set.range e, Q.B n = 0) ∧
  ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
    Q.B (e i) ^ 2 ≤ (C * Real.exp (-μ * H (i.1-1))) ^ 2

end Damping.Terminal.Approximation
