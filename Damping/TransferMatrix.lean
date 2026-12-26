module

public import Damping.TransferBasic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two-dimensional transfer matrices

All matrix norms in this module are Euclidean operator norms. The
determinant formula for the physical transfer differs from the formula
for the exponentially reduced transfer.
-/

noncomputable section
namespace Damping.Transfer

open Matrix
open scoped Matrix.Norms.L2Operator

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := EuclideanSpace ℝ (Fin 2)

/-- The transfer applied to one pair of Cauchy data. -/
abbrev act (A : Mat) : Vec →ₗ[ℝ] Vec := Matrix.toEuclideanLin A

theorem act_apply (A : Mat) (z : Vec) (i : Fin 2) :
    act A z i = A i 0 * z 0 + A i 1 * z 1 := by
  change (A *ᵥ z.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem act_mul (A B : Mat) (z : Vec) : act (A*B) z = act A (act B z) := by
  ext i
  simp only [act_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem act_sub (A B : Mat) (z : Vec) : act (A-B) z = act A z - act B z := by
  rw [act, map_sub]
  rfl

theorem act_one (z : Vec) : act 1 z = z := by
  ext i
  fin_cases i <;> simp

theorem norm_act_le (A : Mat) (z : Vec) : ‖act A z‖ ≤ ‖A‖ * ‖z‖ :=
  Matrix.l2_opNorm_mulVec A z.ofLp

theorem vec_norm_sq (z : Vec) : ‖z‖^2 = z 0^2 + z 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

def wedge (z w : Vec) := z 0 * w 1 - z 1 * w 0

theorem wedge_act (A : Mat) (z w : Vec) :
    wedge (act A z) (act A w) = A.det * wedge z w := by
  simp only [wedge, act_apply, Matrix.det_fin_two]
  ring

theorem wedge_bound (z w : Vec) : |wedge z w| ≤ ‖z‖ * ‖w‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, vec_norm_sq, vec_norm_sq]
  unfold wedge
  nlinarith only [sq_nonneg (z 0 * w 0 + z 1 * w 1)]

variable {I : Set ℝ} {ρ d a b : ℝ} {c : ℝ → ℝ}

/-- A matrix whose columns are the reduced solutions with identity initial frame. -/
theorem reduced_det_one (A : ℝ → Mat)
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hA : A a = 1)
    (h : ∀ j t, t ∈ I → ReducedAt I ρ d c (fun s => A s 0 j) (fun s => A s 1 j) t) :
    (A b).det = 1 := by
  rw [Matrix.det_fin_two, reduced_wronskian hI ha hb (h 0) (h 1), hA]
  simp

/-- The same normalization on the physical frame gives strict contraction of area
when the damping and the time interval are positive. -/
theorem damped_det (A : ℝ → Mat)
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hA : A a = 1)
    (h : ∀ j t, t ∈ I → DampedAt I ρ d c (fun s => A s 0 j) (fun s => A s 1 j) t) :
    (A b).det = Real.exp (-2*d*(b-a)) := by
  rw [Matrix.det_fin_two, damped_wronskian hI ha hb (h 0) (h 1), hA]
  simp

/-- Quarter-turn for the two-dimensional adjugate identity. -/
def J : Mat := !![0, 1; -1, 0]

theorem J_unit : Jᴴ * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem J_norm : ‖J‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [J_unit, norm_one] at he
  nlinarith [norm_nonneg J]

theorem adjugate_eq (A : Mat) : A.adjugate = Jᴴ * Aᴴ * J := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem adjugate_bound (A : Mat) : ‖A.adjugate‖ ≤ ‖A‖ := by
  rw [adjugate_eq]
  calc
    _ ≤ ‖Jᴴ * Aᴴ‖ * ‖J‖ := norm_mul_le _ _
    _ ≤ ‖Jᴴ‖ * ‖Aᴴ‖ * ‖J‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose,
      J_norm, one_mul, mul_one]

theorem adjugate_norm (A : Mat) : ‖A.adjugate‖ = ‖A‖ := by
  have he : A.adjugate.adjugate = A := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hl := adjugate_bound A.adjugate
  rw [he] at hl
  exact le_antisymm (adjugate_bound A) hl

theorem inv_eq_adj {A : Mat} (hA : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, hA]
  simp

theorem norm_inv {A : Mat} (hA : A.det = 1) : ‖A⁻¹‖ = ‖A‖ := by
  rw [inv_eq_adj hA, adjugate_norm]

theorem norm_inv_sub_inv {A B : Mat} (hA : A.det = 1) (hB : B.det = 1) :
    ‖A⁻¹ - B⁻¹‖ = ‖A - B‖ := by
  have h : A.adjugate - B.adjugate = (A-B).adjugate := by
    rw [adjugate_eq, adjugate_eq, adjugate_eq, Matrix.conjTranspose_sub, mul_sub, sub_mul]
  rw [inv_eq_adj hA, inv_eq_adj hB, h, adjugate_norm]

end Damping.Transfer
