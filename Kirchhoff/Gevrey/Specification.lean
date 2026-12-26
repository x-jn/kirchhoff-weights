module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Standalone formulation of the Gevrey question

Only Mathlib is imported. The order and radius are quantified after the
choice of a common solution. The time derivative at zero is from the right.
-/

/-- A named proof for the ordinary numeral two. This keeps the implicit
proof in real and extended-real literals identical across module boundaries. -/
theorem Kirchhoff.numeralTwo : Nat.AtLeastTwo 2 := inferInstance

noncomputable section
namespace Kirchhoff.SineString
attribute [local instance] Kirchhoff.numeralTwo

open Real Set Filter MeasureTheory
open scoped Topology ContDiff

def coefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 π, f x * (√(2 / π) * sin (((n : ℝ) + 1) * x))

def dt (u : ℝ → ℝ → ℝ) (t x : ℝ) :=
  derivWithin (fun r => u r x) (Ici 0) t

def S (f : ℝ → ℝ) := ∫ x in Ioo 0 π, (deriv f x)^2

def energy (f g : ℝ → ℝ) := (∫ x in Ioo 0 π, (g x)^2) + S f + (S f)^2 / 2

def solution (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π)) ∧
  (∀ x ∈ Icc 0 π, u 0 x = f x ∧ dt u 0 x = g x) ∧
  (∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t π = 0) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 π,
    HasDerivWithinAt (fun r => u r x) (dt u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => dt u r x) (dt (dt u) t x) (Ici 0) t) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 π,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x) ∧
  (∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 π) ∧
    IntegrableOn (fun x => dt u t x ^ 2) (Ioo 0 π)) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 π,
    dt (dt u) t x + (1 + S (u t)) * (-deriv (deriv (u t)) x) = 0)

def weighted (s r : ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n : ℕ => exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
    (((n : ℝ) + 1)^2 * coefficient f n ^ 2 + coefficient g n ^ 2))

def powerTerm (b : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  (((n : ℝ) + 1) ^ (2 * b) * coefficient f n)^2

def domain (b : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 π)) ∧ Summable (powerTerm b f)

def distanceTerm (f g : ℝ → ℝ) (a b : ℕ → ℝ) (n : ℕ) :=
  (((n : ℝ) + 1) * coefficient f n - a n)^2 + (coefficient g n - b n)^2

/-- The statement compared across the two proof entry points. -/
def result : Prop :=
  ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, domain k f ∧ domain k g) ∧
    (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → weighted s r f g) ∧
    solution T f g u ∧
    (∀ t ∈ Ico 0 T, ∀ b : ℝ, domain b (u t) ∧ domain b (dt u t)) ∧
    (∀ t ∈ Ico 0 T, energy (u t) (dt u t) = energy (u 0) (dt u 0)) ∧
    (∀ (T' : ℝ) (v : ℝ → ℝ → ℝ), solution T' f g v → T' ≤ T ∧
      ∀ t ∈ Ico 0 T, t ∈ Ico 0 T' → ∀ x ∈ Icc 0 π, u t x = v t x ∧ dt u t x = dt v t x) ∧
    (∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
      (∀ t ∈ Ico 0 T, Summable (distanceTerm (u t) (dt u t) a b)) ∧
      ¬ Tendsto (fun t => ∑' n, distanceTerm (u t) (dt u t) a b n) (𝓝[<] T) (𝓝 0)) ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => (∑' n, powerTerm (1/2 + σ) (u t) n) +
        (∑' n, powerTerm σ (dt u t) n)) (𝓝[<] T) atTop

end Kirchhoff.SineString
