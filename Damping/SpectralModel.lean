module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Spectral coordinates and Borel multipliers

A multiplication representation is an onto isometry with a measurable
nonnegative frequency. The graph identity specifies both the values and
the full domain of the original operator.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace
namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}

def Represents (A : H →ₗ.[𝕜] H) (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) : Prop :=
  Measurable ω ∧ (∀ y, 0 ≤ ω y) ∧
    ∀ x z : H, (x,z) ∈ A.graph ↔ ∀ᵐ y ∂ν, U z y = (ω y)^2 • U x y

/-- The graph relation of a real multiplier, in the original Hilbert space. -/
def Multiplies (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (w : Y → ℝ) (x z : H) : Prop :=
  ∀ᵐ y ∂ν, U z y = w y • U x y

def InDom (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (w : Y → ℝ) (x : H) : Prop :=
  ∃ z, Multiplies U w x z

/-- Frequencies are for the square root. The operator power A^q has
symbol ω^(2q). This definition is used for nonnegative q. -/
def InPower (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω : Y → ℝ) (q : ℝ) (x : H) : Prop :=
  InDom U (fun y => (ω y) ^ (2 * q)) x

end Damping.Spectral
