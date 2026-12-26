module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Classical blow-up for the unforced Dirichlet string

All functions are real. Space integrals are Lebesgue integrals over the open interval.
Only restrictions of the representatives to the physical strip enter the assertion.
The power domains and the strong topology are given in normalized sine coordinates.
-/

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A zero-based index enumerates the positive integer frequencies. -/
def freq (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Normalized Dirichlet eigenfunction with eigenvalue `freq n ^ 2`. -/
def sine (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (freq n * x)

/-- Real sine coefficient with respect to Lebesgue measure. -/
def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, f x * sine n x

/-- Coefficient of the spectral power `A^s f`. -/
def mode (s : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  freq n ^ (2 * s) * coeff f n

/-- Power domain for the positive Dirichlet Laplacian. -/
def InDomain (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => mode s f n ^ 2)

/-- Squared norm of `A^s f`, used together with `InDomain s f`. -/
def normSq (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n, mode s f n ^ 2

/-- Differentiation in time is from the right at the initial time. -/
def velocity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun r => u r x) (Ici 0) t

/-- Second time derivative. -/
def acceleration (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  velocity (velocity u) t x

/-- Positive Laplacian in the interior. The solution imposes zero endpoint values. -/
def laplacian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x

/-- Squared norm of the spatial derivative. -/
def strain (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, deriv f x ^ 2

/-- The conserved quantity uses the same spatial derivative as the equation. -/
def doubledEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) + strain (u t) + strain (u t) ^ 2 / 2

/-- Smoothness includes the initial time and both endpoints. The derivative and
integrability conditions make the meaning of every term of the equation explicit. -/
structure SmoothSolution (u : ℝ → ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, u 0 x = u₀ x ∧ velocity u 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity u r x) (acceleration u t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity u t x ^ 2) (Ioo 0 Real.pi)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration u t x + (1 + strain (u t)) * laplacian (u t) x = 0

/-- Contribution to squared energy-space distance from the pair `(a,b)`.
Here `a` represents coefficients of the half-power of the limiting displacement. -/
def energyDiff (u : ℝ → ℝ → ℝ) (t : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (freq n * coeff (u t) n - a n) ^ 2 + (coeff (velocity u t) n - b n) ^ 2

/-- No strong left limit in the product of the half-power domain and real L². -/
def NoStrongTrace (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
    (∀ t ∈ Ico 0 T, Summable (energyDiff u t a b)) ∧
    ¬ Tendsto (fun t => ∑' n, energyDiff u t a b n) (𝓝[<] T) (𝓝 0)

/-- One set of smooth data and one classical solution exhibit the full left-limit
divergence simultaneously for every strictly positive real exponent. -/
def ClassicalBlowup : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, InDomain (k : ℝ) u₀ ∧ InDomain (k : ℝ) u₁) ∧
    SmoothSolution u T u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

end Kirchhoff
