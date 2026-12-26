module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # The signed word integrals and their frequency ratio -/

namespace Kirchhoff.Certificate.Table

/-- The strict rational window has width one ten-thousandth. -/
structure Window (k : ℕ) (C D : ℝ) : Prop where
  C_neg : C < 0
  D_pos : 0 < D
  square : (Real.sqrt (D / (-C))) ^ 2 = D / (-C)
  lower : (k : ℝ) / 10000 < Real.sqrt (D / (-C))
  upper : Real.sqrt (D / (-C)) < ((k : ℝ) + 1) / 10000

end Kirchhoff.Certificate.Table
