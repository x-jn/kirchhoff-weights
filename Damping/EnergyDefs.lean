module

public import Damping.LocalDefs
public import Damping.ModalBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Spectral energy and dissipation

The potential is the primitive of the Kirchhoff modulus. The dissipation
on the high-frequency set involves both components of the modal energy.
The measure is arbitrary and the inner product is the real one.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y]

/-- On the nonnegative half-line this is the potential of the equation. -/
def potential (m : ℝ → ℝ) (S : ℝ) : ℝ := ∫ s in (0 : ℝ)..S, m s

/-- The conserved quantity in the absence of damping. -/
def total (ν : Measure Y) (ω : Y → ℝ) (m : ℝ → ℝ) (u v : Y → E) : ℝ :=
  (∫ y, ‖v y‖ ^ 2 ∂ν) + potential m (Local.strain ν ω u)

/-- The quantity in Step 2 of the global existence proof. -/
def dissipation (ν : Measure Y) (ω g : Y → ℝ) (c : ℝ) (u v : Y → E) : ℝ :=
  ∫ y in {y | 1 ≤ ω y}, g y * Modal.energy c (ω y • u y) (v y) ∂ν

/-- The boundary term that recovers displacement dissipation. -/
def cross (ν : Measure Y) (ω g : Y → ℝ) (u v : Y → E) : ℝ :=
  ∫ y in {y | 1 ≤ ω y}, g y / ω y * ⟪ω y • u y, v y⟫ ∂ν

end Damping.Energy
