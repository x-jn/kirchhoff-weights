module

public import Kirchhoff.Statement
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-! The derivative classes of the odd periodic extension. -/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter
open scoped ContDiff

structure DCSequence (M : ℕ → ℝ) : Prop where
  zero : M 0 = 1
  pos : ∀ k, 0 < M k
  convex : ∀ k, M (k+1)^2 ≤ M k * M (k+2)
  growth : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop

def OddSmooth (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧ ∀ x, F (-x) = -F x

def DerivBound (M : ℕ → ℝ) (F : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k x, |iteratedDeriv k F x| ≤ C * B^k * M k

def Roumieu (M : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, EqOn F f (Icc 0 Real.pi) ∧ OddSmooth F ∧
    ∃ B : ℝ, 0 < B ∧ DerivBound M F B

def Beurling (M : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, EqOn F f (Icc 0 Real.pi) ∧ OddSmooth F ∧
    ∀ B : ℝ, 0 < B → DerivBound M F B

def QuasiAnalytic (M : ℕ → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, OddSmooth F → (∃ B : ℝ, 0 < B ∧ DerivBound M F B) →
    (∃ x : ℝ, ∀ k : ℕ, iteratedDeriv k F x = 0) → ∀ y, F y = 0

end Kirchhoff.Weights
