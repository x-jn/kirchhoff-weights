module

public import Weights.DomainTests
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial kernels for local regularity of the Euclidean Laplacian
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)}

structure Profile where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  vanish : ∀ s : ℝ, 1 ≤ s → f s = 0

def kernel (θ : Profile) (r : ℝ) (x y : Space d) : ℝ :=
  (r ^ d)⁻¹ * θ.f (‖y - x‖ ^ 2 / r ^ 2)

def average (θ : Profile) (r : ℝ) (x : Space d) (u : H Ω) : ℝ :=
  ∫ y, kernel θ r x y * u y ∂μ Ω

def mass (d : ℕ) (θ : Profile) : ℝ :=
  ∫ y : Space d, θ.f (‖y‖ ^ 2)

end Kirchhoff.Weights.Domains.Radial
