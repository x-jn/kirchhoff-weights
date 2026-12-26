module

public import Kirchhoff.Slow.Inverse
public import Kirchhoff.Slow.FiniteSchedule
public import Kirchhoff.Slow.Matching

@[expose] public section

/-!
# The three slow inverses before detuning

For the connection and for each full-line repetition the inhomogeneous
equation is indexed by the destination of a slow block. The finite middle
is composed in one block. A single constant is chosen for all three
inverse norms before any discretization takes place.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace Kirchhoff.Slow.Pendulum

open Kirchhoff.Hyperbolic
open Inverse Matching

variable {α L β H : ℝ} {p : List (ℝ × ℝ)}

/-- The physical left eigenvectors are the columns (1,L) and (1,-L). -/
def leftBasis (hL : 0 < L) : Basis₂ :=
  { (eigen L).toLinearMap with
    invFun := eigenInv L
    left_inv := eigenInv_eigen hL
    right_inv := eigen_eigenInv hL
    continuous_toFun := (eigen L).continuous
    continuous_invFun := (eigenInv L).continuous }

theorem leftBasis_diagonal (hL : 0 < L) (x : Plane) :
    (leftBasis hL).symm (fderiv ℝ (flow α L 1) left (leftBasis hL x)) =
      (exp (α * L) * x.1, exp (-(α * L)) * x.2) := by
  change eigenInv L (fderiv ℝ (flow α L 1) left (eigen L x)) = _
  rw [fderiv_flow_left, saddle, eigenInv_eigen hL, mul_one, mul_one]

/-- Constant repetition of the time-one map at the issuing saddle. -/
theorem left_solver (hα : 0 < α) (hL : 0 < L) :
    Nonempty (SolutionOperator (fun _ ↦ fderiv ℝ (flow α L 1) left)) := by
  obtain ⟨hu,hs,_⟩ := leftBlock_hyperbolic hα hL
  obtain ⟨G,hG⟩ := constant_inverse (T := fderiv ℝ (flow α L 1) left)
    (leftBasis hL) hu hs (leftBasis_diagonal hL)
  exact ⟨SolutionOperator.of_equiv G hG⟩

/-- Constant repetition of the two consecutive quarter-turns at the receiver. -/
theorem right_solver (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) :
    Nonempty (SolutionOperator (fun _ ↦ fderiv ℝ (cycle α L β H) 0)) := by
  obtain ⟨hu,hs,_,_,hd⟩ := cycle_hyperbolic hα hL hβ hLH
  obtain ⟨G,hG⟩ := constant_inverse (T := fderiv ℝ (cycle α L β H) 0)
    (ContinuousLinearEquiv.refl ℝ Plane) hu hs hd
  exact ⟨SolutionOperator.of_equiv G hG⟩

/-- The transverse connecting orbit uses the same two limiting matrices. -/
theorem Connection.solver (hc : Connection α L β H p)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) :
    Nonempty (SolutionOperator (linear α L β H p)) := by
  obtain ⟨hu,hs,_⟩ := leftBlock_hyperbolic hα hL
  obtain ⟨hu',hs',_,_,hd'⟩ := cycle_hyperbolic hα hL hβ hLH
  have hl : SaddleEnd (linear α L β H p) atBot :=
    ⟨_,leftBasis hL,_,_,hc.left_deriv,hu,hs,leftBasis_diagonal hL⟩
  have hr : SaddleEnd (linear α L β H p) atTop :=
    ⟨_,ContinuousLinearEquiv.refl ℝ Plane,_,_,hc.right_deriv,hu',hs',hd'⟩
  obtain ⟨G,hG⟩ := bounded_inverse hl hr hc.kernel
  exact ⟨SolutionOperator.of_equiv G hG⟩

/-- Select one norm bound valid for all three inverses in the same schedule. -/
theorem Connection.solvers (hc : Connection α L β H p)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) :
    ∃ (K : ℝ) (G : SolutionOperator (linear α L β H p))
        (G₁ : SolutionOperator (fun _ ↦ fderiv ℝ (flow α L 1) left))
        (G₂ : SolutionOperator (fun _ ↦ fderiv ℝ (cycle α L β H) 0)),
      1 ≤ K ∧ ‖G.op‖ ≤ K ∧ ‖G₁.op‖ ≤ K ∧ ‖G₂.op‖ ≤ K := by
  obtain ⟨G⟩ := hc.solver hα hL hβ hLH
  obtain ⟨G₁⟩ := left_solver hα hL
  obtain ⟨G₂⟩ := right_solver hα hL hβ hLH
  refine ⟨max (max 1 ‖G.op‖) (max ‖G₁.op‖ ‖G₂.op‖),G,G₁,G₂, ?_⟩
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩


/-- First choose a finite positive switching schedule and all three bounded
inverses. The only inputs are two positive rates and ordered amplitudes. -/
theorem limiting_solvers (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) :
    ∃ (p : List (ℝ × ℝ)) (K : ℝ) (G : SolutionOperator (linear α L β H p))
        (G₁ : SolutionOperator (fun _ ↦ fderiv ℝ (flow α L 1) left))
        (G₂ : SolutionOperator (fun _ ↦ fderiv ℝ (cycle α L β H) 0)),
      Connection α L β H p ∧
      1 ≤ K ∧ ‖G.op‖ ≤ K ∧ ‖G₁.op‖ ≤ K ∧ ‖G₂.op‖ ≤ K := by
  obtain ⟨p,hp⟩ := limiting_connection hα hL hβ hLH
  obtain ⟨K,G,G₁,G₂,hK⟩ := hp.solvers hα hL hβ hLH
  exact ⟨p,K,G,G₁,G₂,hp,hK⟩

end Kirchhoff.Slow.Pendulum
