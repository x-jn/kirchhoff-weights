module

public import Kirchhoff.Analysis.Diagonal
public import Kirchhoff.Analysis.Duration
public import Kirchhoff.Analysis.Limit
public import Kirchhoff.PDE.Rescale
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Finite prefixes for the dissipative compactness argument

This interface concerns only finite prefix motions. In particular it does
not assume a limit, compatible initial values, a terminal velocity or an
energy defect. The physical time unit is already built into each duration.
The index n denotes frequency n+1. Adapted from Jianuo Xu's
Kirchhoff/Gevrey/FixedTerminalData.lean at ce2beb3e420baa4b9fc26f1520cacfe27ef0c743.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Set Filter
open Kirchhoff.Duration
open scoped Topology NNReal

/-- Node times start at zero. The prefix of order N contains N full
generations. At order zero both paths can be identically zero. -/
structure Approximation (β E : ℝ) (γ : ℝ → ℝ) where
  hβ : β ∈ Ioc 0 (1/2)
  hE : E = β + 1/2
  packet : ℕ → Finset ℕ
  high : ∀ r : ℝ, ∀ᶠ j in atTop, ∀ n ∈ packet j, r ≤ freq n
  X : ℕ → ℝ → ℕ → ℝ
  V : ℕ → ℝ → ℕ → ℝ
  d : ℕ → ℕ → ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  lo_pos : ∀ j, 0 < lo j
  hi_sum : Summable hi
  duration : ∀ N j, j < N → d N j ∈ Icc (lo j) (hi j)
  stopped : ∀ N j, N ≤ j → d N j = 0
  support : ∀ N, ∃ F : Finset ℕ, ∀ t ∈ Icc 0 (start (d N) N), ∀ n ∉ F,
    X N t n = 0 ∧ V N t n = 0
  dx : ∀ N, ∀ t ∈ Icc 0 (start (d N) N), ∀ n,
    HasDerivWithinAt (fun s => X N s n) (freq n * V N t n) (Icc 0 (start (d N) N)) t
  dv : ∀ N, ∀ t ∈ Icc 0 (start (d N) N), ∀ n,
    HasDerivWithinAt (fun s => V N s n)
      (-freq n * (β + modalStrain (X N) t) * X N t n -
       2 * Real.sqrt β * γ (freq n) * V N t n) (Icc 0 (start (d N) N)) t
  upper : ∀ N, ∀ t ∈ Icc 0 (start (d N) N), modalEnergy β (X N) (V N) t ≤ E
  lower : ∀ N, 0 < N → ∀ t ∈ Icc 0 (start (d N) N),
    3 * E / 4 ≤ modalEnergy β (X N) (V N) t
  initial : ∀ N, 0 < N → modalEnergy β (X N) (V N) 0 = E
  A : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ A n
  rapid : ∀ k : ℕ, Summable (fun n => freq n ^ k * A n)
  small : 2 * (∑' n, A n ^ 2) ≤ E / 4
  passive : ∀ N j, j < N → ∀ t ∈ Icc (start (d N) j) (start (d N) (j+1)),
    ∀ n ∉ packet j, |X N t n| ≤ A n ∧ |V N t n| ≤ A n
  B : ℕ → ℝ
  prepared : ∀ n, ∀ᶠ N in atTop, X N 0 n ^ 2 + V N 0 n ^ 2 ≤ B n ^ 2

end Damping.Terminal
