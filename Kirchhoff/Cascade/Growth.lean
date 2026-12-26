module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section

namespace Kirchhoff.Cascade

/-- Exponential growth of the extra waiting time, fixed before choosing J. -/
class Growth where
  rate : ℝ
  pos : 0 < rate
  step : Real.exp rate ≤ 2

set_option linter.concreteInstances false

variable [Growth]

/-- The integer wait is independent of the truncation. -/
def waitBase (J j : ℕ) : ℕ := (J + j) ^ 2 + ⌈Real.exp (Growth.rate * j)⌉₊

def H (J j : ℕ) : ℝ := (waitBase J j : ℝ)

/-- The physical frequency grows as the cube of the clock multiplier. -/
class Speed (a : ℝ) : Prop where
  slope_eq : Growth.rate = Real.log a / 3

end Kirchhoff.Cascade
