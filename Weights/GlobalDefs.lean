module

public import Kirchhoff.PDE.Sine
public import Kirchhoff.Dynamics.Flow

@[expose] public section

/-! Galerkin trajectories and their target on the full positive half-line. -/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

/-- The arguments are frequency times displacement, and velocity. -/
def WeightedEnergy (φ : ℝ → ℝ) (r : ℝ) (a b : ℕ → ℝ) : Prop :=
  Summable (fun n => Real.exp (r * φ (freq n)) * freq n * ((a n)^2 + (b n)^2))

def trunc (a b : ℕ → ℝ) (N : ℕ) : ℝ → Modal.State (Fin N) :=
  Modal.flow 1 (fun i => freq (i : ℕ)) (fun i => a i, fun i => b i)

def tx (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if h : n < N then (trunc a b N t).1 ⟨n,h⟩ else 0

def tv (a b : ℕ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if h : n < N then (trunc a b N t).2 ⟨n,h⟩ else 0

def Controlled (a b : ℕ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ L : ℝ, 0 < L ∧ ∀ N t, t ∈ Icc 0 T → ∀ n,
    tx a b N t n ^ 2 + tv a b N t n ^ 2 ≤ L * (a n ^ 2 + b n ^ 2)

/-- The limiting system includes the zero time and a summable local
dominator for the energy. This makes the series defining the stiffness
unambiguous and also keeps the input weight along the trajectory. -/
structure GlobalModes (a b : ℕ → ℝ) (x v : ℝ → ℕ → ℝ) : Prop where
  at_zero : ∀ n, x 0 n = a n ∧ v 0 n = b n
  bound : ∀ T : ℝ, 0 < T → ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 T, ∀ n,
    x t n ^ 2 + v t n ^ 2 ≤ L * (a n ^ 2 + b n ^ 2)
  summable : ∀ t ≥ 0, Summable (fun n => x t n ^ 2)
  dx : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t
  dv : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => v s n)
    (-freq n * (1 + ∑' j, x t j ^ 2) * x t n) (Ici 0) t

end Kirchhoff.Weights
