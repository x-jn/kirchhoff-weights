module

public import Weights.DomainTests

@[expose] public section

/-!
# Local radial coordinates for a smooth cometric

The fibre variable is an initial **covector** in the chart. Accordingly the
vertical derivative of the exponential at zero is the cometric G(x).
-/

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ}

/-- Squared radial coordinate in terms of the initial momentum. -/
def radialSquare (G : Space d → Space d →L[ℝ] Space d)
    (L : Space d × Space d → Space d) (z : Space d × Space d) : ℝ :=
  ⟪G z.1 (L z), L z⟫

/-- Euclidean gradient in the second chart argument. -/
def grad₂ (q : Space d × Space d → ℝ) (z : Space d × Space d) : Space d :=
  _root_.gradient (fun y => q (z.1,y)) z.2

/-- Smooth normal coordinates near a pair of coincident points. The fibre
sets in T are star-shaped about the zero covector. -/
structure Radial (G : Space d → Space d →L[ℝ] Space d) (V : Set (Space d)) (a : Space d) where
  D : Set (Space d × Space d)
  T : Set (Space d × Space d)
  exp : Space d × Space d → Space d
  log : Space d × Space d → Space d
  moment : Space d × Space d → Space d
  open_D : IsOpen D
  open_T : IsOpen T
  mem_D : (a,a) ∈ D
  mem_T : (a,0) ∈ T
  sub_D : D ⊆ V ×ˢ V
  sub_T : T ⊆ V ×ˢ univ
  star : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T
  smooth_exp : ContDiffOn ℝ ∞ exp T
  smooth_log : ContDiffOn ℝ ∞ log D
  smooth_moment : ContDiffOn ℝ ∞ moment D
  map_exp : ∀ z ∈ T, (z.1,exp z) ∈ D
  map_log : ∀ z ∈ D, (z.1,log z) ∈ T
  log_exp : ∀ z ∈ T, log (z.1,exp z) = z.2
  exp_log : ∀ z ∈ D, exp (z.1,log z) = z.2
  exp_zero : ∀ x, (x,0) ∈ T → exp (x,0) = x
  log_diag : ∀ x, (x,x) ∈ D → log (x,x) = 0
  smooth_q : ContDiffOn ℝ ∞ (radialSquare G log) D
  d_q : ∀ z ∈ D, ∀ w : Space d × Space d, fderiv ℝ (radialSquare G log) z w =
    2 * (⟪moment z, w.2⟫ - ⟪log z, w.1⟫)
  grad_eq : ∀ z ∈ D, grad₂ (radialSquare G log) z = (2 : ℝ) • moment z
  eikonal : ∀ z ∈ D,
    ⟪G z.2 (grad₂ (radialSquare G log) z), grad₂ (radialSquare G log) z⟫ =
      4 * radialSquare G log z
  radial : ∀ z ∈ D,
    fderiv ℝ log z (0,G z.2 (grad₂ (radialSquare G log) z)) = (2 : ℝ) • log z
  d_log_diag : ∀ x, (x,x) ∈ D → ∀ w, fderiv ℝ log (x,x) (0,G x w) = w

namespace Radial

variable {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}
  {a : Space d} (R : Radial G V a)

abbrev q := radialSquare G R.log

abbrev grad := grad₂ R.q

theorem q_diag (x : Space d) (hx : (x,x) ∈ R.D) : R.q (x,x) = 0 := by
  simp only [q, radialSquare, R.log_diag x hx, map_zero, inner_zero_left]

theorem eq_of_log_eq_zero {z : Space d × Space d} (hz : z ∈ R.D)
    (he : R.log z = 0) : z.1 = z.2 := by
  have hm := R.map_log _ hz
  have h := R.exp_log _ hz
  rw [he] at hm h
  rw [R.exp_zero _ hm] at h
  exact h

theorem q_pos (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫)
    {z : Space d × Space d} (hz : z ∈ R.D) (hne : z.1 ≠ z.2) : 0 < R.q z :=
  hp _ (R.sub_D hz).1 _ (fun h => hne (R.eq_of_log_eq_zero hz h))

end Radial

end Kirchhoff.Weights.Domains.Chart
