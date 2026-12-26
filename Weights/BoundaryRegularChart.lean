module

public import Weights.ConeGeometry

/-!
# Local graph translations

A chart for the boundary argument records only the geometry. The family is
defined on an open displacement set around zero. On a smaller spatial patch
its parameter velocities are the graph tangents. It acts by global smooth
changes of variables so the form domain can be transported directly.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set
open scoped ContDiff

variable {d : ℕ}

/-- Geometric data used for tangential differentiation and extension.
The index n represents the redundant parameter, with velocity zero. -/
structure GraphChart (Ω : Set (Space d)) (x₀ : Space d) where
  U : Set (Space d)
  P : Set (Space d)
  n : Fin d
  Φ : Space d → Space d → Space d
  Ψ : Space d → Space d → Space d
  b : Fin d → Space d → Space d → ℝ
  openU : IsOpen U
  subset : U ⊆ Ω
  cone : LocalCone x₀ Ω U
  openP : IsOpen P
  zero : (0 : Space d) ∈ P
  convex : Convex ℝ P
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Φ) (P ×ˢ univ)
  smoothInv : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (P ×ˢ univ)
  left : ∀ p ∈ P, Function.LeftInverse (Ψ p) (Φ p)
  right : ∀ p ∈ P, Function.RightInverse (Ψ p) (Φ p)
  maps : ∀ p ∈ P, MapsTo (Φ p) Ω Ω
  mapsInv : ∀ p ∈ P, MapsTo (Ψ p) Ω Ω
  origin : Φ 0 = id
  smoothCoeff : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (b i)) (P ×ˢ univ)
  normal : ∀ p ∈ P, ∀ x, b n p x = -1
  tangent : ∀ i, ∀ p ∈ P, ∀ x ∈ U, HasDerivAt (fun r : ℝ => Φ (p + r • dir i) x)
    (dir i + b i p x • dir n) 0

end Kirchhoff.Weights.Domains
