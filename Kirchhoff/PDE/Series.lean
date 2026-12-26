module

public import Kirchhoff.Statement

@[expose] public section

/-! # Real sine series and the system of modal equations

The displacement variable is multiplied by the positive frequency, whereas
the velocity is expressed directly in normalized sine coordinates.
-/

noncomputable section

namespace Kirchhoff

open Set

/-- A sine series with coefficients in normalized coordinates. -/
def sineSeries (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, a n * sine n y

/-- Displacement from frequency-weighted coefficients. -/
def displacement (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  sineSeries (fun n => a n / freq n) y

/-- Reconstruction of the displacement from the frequency-weighted modes. -/
def reconstruct (x : ℝ → ℕ → ℝ) (t y : ℝ) : ℝ :=
  displacement (x t) y

/-- All polynomial moments have absolutely summable majorants on compact time intervals. -/
def RapidOn (T : ℝ) (a : ℝ → ℕ → ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ k : ℕ, ∃ M : ℕ → ℝ, Summable M ∧
    ∀ t ∈ Icc 0 τ, ∀ n, freq n ^ k * |a t n| ≤ M n

/-- Squared size of the sequence of frequency-weighted displacements. -/
def modalStrain (x : ℝ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, (x t n) ^ 2

/-- Doubled modal energy with the constant offset b. -/
def modalEnergy (b : ℝ) (x v : ℝ → ℕ → ℝ) (t : ℝ) : ℝ :=
  modalStrain v t + b * modalStrain x t + modalStrain x t ^ 2 / 2

/-- The infinite system at constant offset b, including its local decay estimates. -/
structure ModalSolution (b T : ℝ) (x v : ℝ → ℕ → ℝ) : Prop where
  rapidX : RapidOn T x
  rapidV : RapidOn T v
  dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
    (-(freq n) * (b + modalStrain x t) * x t n) (Ici 0) t

end Kirchhoff
