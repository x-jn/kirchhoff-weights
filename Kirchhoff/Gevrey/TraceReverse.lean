module

public import Kirchhoff.Gevrey.FixedTerminalData
public import Kirchhoff.Gevrey.Averaging

@[expose] public section

/-!
# Backward modal estimates on the finite systems

The packet already has a fixed fraction of the energy at its entrance.
Its Euclidean energy has a relative derivative bound at every time of the
finite flow. The estimate uses no derivative of the common coefficient.

The packet estimate uses the argument of Jianuo Xu, Analysis/TerminalData
at 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0), with zero offsets.
-/

noncomputable section
namespace Kirchhoff.Gevrey.TraceReverse

open Real Set Finset Duration
open Terminal (packet)
open FixedTerminal (Approximation)
open Averaging (Distortion)

variable {β E t s : ℝ} {N j : ℕ} (P : Approximation β E)

/-- The first modal component already contains the physical frequency. -/
def mass (N n : ℕ) (t : ℝ) := P.X N t n ^ 2 + P.V N t n ^ 2

theorem mass_nonneg (N n : ℕ) (t : ℝ) : 0 ≤ mass P N n t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem step (hj : j < N) : start (P.d N) j ≤ start (P.d N) (j+1) := by
  rw [start_succ]
  exact le_add_of_nonneg_right ((P.lo_pos j).le.trans (P.duration N j hj).1)

theorem active (hj : j < N) :
    E / 2 ≤ ∑ n ∈ packet P.slot j, mass P N n (start (P.d N) j) := by
  let t := start (P.d N) j
  have h := Escape.active_of_passive P.hβ P.hE
    (show (0:ℝ) ∈ Icc 0 (β/2) from ⟨le_rfl,(half_pos P.hβ.1).le⟩)
    (show (0:ℝ) ≤ 0 from le_rfl) (P.X_sq N t) (P.V_sq N t)
    (by simpa [modalEnergy,modalStrain] using P.energy N t)
    P.square P.small (P.passive N j hj t (left_mem_Icc.mpr (step P hj)))
  exact (show E/2 ≤ E-E/2 by linarith).trans h

theorem stiffness (N : ℕ) (t : ℝ) :
    |1 - (β + modalStrain (P.X N) t)| ≤ 2 := by
  have hx := Approximation.strain_nonneg (P.X N) t
  have hv := Approximation.strain_nonneg (P.V N) t
  have he := P.energy N t
  unfold modalEnergy at he
  have hb : modalStrain (P.X N) t ≤ 2 := by
    nlinarith only [he, P.hE.2, hv, mul_nonneg P.hβ.1.le hx,
      sq_nonneg (modalStrain (P.X N) t - 1)]
  rw [abs_le]
  constructor <;> linarith only [hx,hb,P.hβ.1,P.hβ.2]

def slope (N n : ℕ) (t : ℝ) :=
  freq n * (1 - (β + modalStrain (P.X N) t)) * (2 * P.X N t n * P.V N t n)

theorem deriv_mass (N n : ℕ) (t : ℝ) :
    HasDerivAt (mass P N n) (slope P N n t) t := by
  apply (((P.dx N t n).fun_pow 2).fun_add ((P.dv N t n).fun_pow 2)).congr_deriv
  unfold slope
  ring

theorem slope_bound (N n : ℕ) (t : ℝ) :
    |slope P N n t| ≤ 2 * freq n * mass P N n t := by
  have hc : |2 * P.X N t n * P.V N t n| ≤ mass P N n t := by
    rw [abs_le,mass]
    constructor <;> nlinarith only [sq_nonneg (P.X N t n + P.V N t n),
      sq_nonneg (P.X N t n - P.V N t n)]
  rw [slope,abs_mul,abs_mul,abs_of_pos (freq_pos n),mul_comm 2 (freq n)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (stiffness P N t) (freq_pos n).le)
    hc (abs_nonneg _) (by have := freq_pos n; positivity)

theorem backward (N n : ℕ) (hst : s ≤ t) :
    mass P N n s ≤ exp (2 * freq n * (t-s)) * mass P N n t :=
  (Distortion.of_deriv hst (fun r _ => deriv_mass P N n r)
    (fun r _ => slope_bound P N n r)).backward

/-- Converting the product norm to Euclidean energy costs a factor two
only once, independently of how many returns are crossed. -/
theorem far_square {x v y w r : ℝ} (h : ‖(x,v)‖ ≤ exp r * ‖(y,w)‖) :
    x^2 + v^2 ≤ exp (1 + 2*r) * (y^2 + w^2) := by
  have hy : ‖(y,w)‖ ^ 2 ≤ y^2+w^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |y| |w| with h' | h'
    · rw [max_eq_right h',sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h',sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hx : x^2 + v^2 ≤ 2 * ‖(x,v)‖^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (sq_le_sq.mpr ((le_max_left |x| |v|).trans (le_abs_self _)))
      (sq_le_sq.mpr ((le_max_right |x| |v|).trans (le_abs_self _)))
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_pow,← mul_assoc,exp_add,two_mul r,exp_add,← sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1])
    (sq_nonneg _)) hy (sq_nonneg _) (by positivity)

end Kirchhoff.Gevrey.TraceReverse

#print axioms Kirchhoff.Gevrey.TraceReverse.active
#print axioms Kirchhoff.Gevrey.TraceReverse.backward
#print axioms Kirchhoff.Gevrey.TraceReverse.far_square
