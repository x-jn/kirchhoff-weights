module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# Spectral Cauchy data and the solution concept

All equations use real time, also when the scalar spectral fibres are complex.
The ambient measure need not be finite or σ-finite. Null sets in the modal
equations are independent of time. We keep the displacement as an unknown
even on the zero spectral subspace.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y]

/-- One modal trajectory, with prescribed initial time and initial values.
The first differential equation recovers the kernel component of the displacement. -/
structure IsModal (J : Set ℝ) (a ω g : ℝ) (c : ℝ → ℝ) (u₀ v₀ : E)
    (u v : ℝ → E) : Prop where
  initialU : u a = u₀
  initialV : v a = v₀
  du : ∀ t ∈ J, HasDerivWithinAt u (v t) J t
  dv : ∀ t ∈ J, HasDerivWithinAt v
    ((-(ω * c t)) • (ω • u t) - (2 * g) • v t) J t

/-- The nonnegative density controlling the two differentiated components of the
graph norm. Its integral also bounds derivatives of the squared displacement energy. -/
def density (ω : ℝ) (u v : E) : ℝ :=
  (1 + ω) * (‖ω • u‖ ^ 2 + ‖v‖ ^ 2)

/-- Membership in the spectral graph domain D, expressed using measurable representatives. -/
structure InDomain (ν : Measure Y) (ω : Y → ℝ) (u v : Y → E) : Prop where
  measU : AEStronglyMeasurable u ν
  measV : AEStronglyMeasurable v ν
  disp : Integrable (fun y => ‖u y‖ ^ 2) ν
  weighted : Integrable (fun y => density (ω y) (u y) (v y)) ν

/-- Squared norm of the spectrally differentiated displacement. -/
def strain (ν : Measure Y) (ω : Y → ℝ) (u : Y → E) : ℝ :=
  ∫ y, ‖ω y • u y‖ ^ 2 ∂ν

/-- Spectral solution in D. The integral in the continuity clause is the squared
graph distance. Finiteness follows from `domain` and nonnegative frequency.
The coefficient is defined pointwise from the displacement, with no choice of
a time-dependent null set in the differential equations. -/
structure IsSolution (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (J : Set ℝ) (a : ℝ) (u₀ v₀ : Y → E) (u v : ℝ → Y → E) : Prop where
  start : a ∈ J
  domain : ∀ t ∈ J, InDomain ν ω (u t) (v t)
  cont : ∀ t ∈ J, Tendsto
    (fun s => ∫ y, (‖u s y - u t y‖ ^ 2 +
      density (ω y) (u s y - u t y) (v s y - v t y)) ∂ν) (𝓝[J] t) (𝓝 0)
  modes : ∀ᵐ y ∂ν, IsModal J a (ω y) (g y) (fun t => m (strain ν ω (u t)))
    (u₀ y) (v₀ y) (fun t => u t y) (fun t => v t y)

end Damping.Local
