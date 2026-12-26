module

public import Weights.GlobalDefs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite mode bounds for the quasi-analytic implication

The first frequency moment of the energy of the linear oscillators dominates
the derivative of their common stiffness. Its primitive controls growth in
each mode without a factor depending on the cutoff. All times are physical.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Galerkin

open Set Filter MeasureTheory
variable {N : ℕ}

/-- The instantaneous linear energy. The Hamiltonian counts only half of
the quartic term obtained by summing this expression over all modes. -/
def e (z : Modal.State (Fin N)) (i : Fin N) : ℝ :=
  z.2 i ^ 2 + Modal.coeff 1 z * z.1 i ^ 2

def first (z : Modal.State (Fin N)) : ℝ :=
  ∑ i : Fin N, freq (i : ℕ) * e z i

def coefficientRate (z : Modal.State (Fin N)) : ℝ :=
  ∑ i, 2 * z.1 i * (freq (i : ℕ) * z.2 i)

theorem coeff_one_le (z : Modal.State (Fin N)) : 1 ≤ Modal.coeff 1 z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pair_le (z : Modal.State (Fin N)) (i : Fin N) :
    z.1 i ^ 2 + z.2 i ^ 2 ≤ e z i := by
  rw [e, add_comm]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (coeff_one_le z))

theorem e_nonneg (z : Modal.State (Fin N)) (i : Fin N) : 0 ≤ e z i :=
  (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (pair_le z i)

theorem sum_e_le (z : Modal.State (Fin N)) :
    ∑ i, e z i ≤ 2 * Modal.energy 1 z := by
  simp only [e, Modal.energy, Modal.coeff, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hx, hv]

theorem first_nonneg (z : Modal.State (Fin N)) : 0 ≤ first z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (freq_pos _).le (e_nonneg _ _)

theorem rate_le (z : Modal.State (Fin N)) : coefficientRate z ≤ first z := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = freq (i : ℕ) * (2 * z.1 i * z.2 i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((show 2 * z.1 i * z.2 i ≤ z.1 i ^ 2 + z.2 i ^ 2 by
        linarith only [sq_nonneg (z.1 i - z.2 i)]).trans (pair_le z i)) (freq_pos _).le

variable (a b : ℕ → ℝ) (N : ℕ)

theorem coeff_deriv (t : ℝ) :
    HasDerivAt (fun s => Modal.coeff 1 (trunc a b N s))
      (coefficientRate (trunc a b N t)) t := by
  let ν (i : Fin N) := freq (i : ℕ)
  have h : HasDerivAt (trunc a b N) (Modal.field 1 ν (trunc a b N t)) t :=
    Modal.hasDerivAt_flow _ _ _ _
  have hx := (Modal.hasDerivAt_field_iff.mp h).1
  unfold Modal.coeff
  apply HasDerivAt.const_add
  simpa [coefficientRate, ν] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hx i).fun_pow 2)

theorem e_deriv (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s => e (trunc a b N s) i)
      (coefficientRate (trunc a b N t) * (trunc a b N t).1 i ^ 2) t := by
  let ν (j : Fin N) := freq (j : ℕ)
  have h : HasDerivAt (trunc a b N) (Modal.field 1 ν (trunc a b N t)) t :=
    Modal.hasDerivAt_flow _ _ _ _
  obtain ⟨hx, hv⟩ := Modal.hasDerivAt_field_iff.mp h
  convert ((hv i).fun_pow 2).fun_add
    ((coeff_deriv a b N t).fun_mul ((hx i).fun_pow 2)) using 1
  · rfl
  norm_num
  ring

/-- A smooth scalar clock for each finite solution. -/
def clock (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, first (trunc a b N s)

theorem clock_zero : clock a b N 0 = 0 := intervalIntegral.integral_same

theorem clock_deriv (t : ℝ) :
    HasDerivAt (clock a b N) (first (trunc a b N t)) t := by
  have hc : Continuous (fun s => first (trunc a b N s)) := by
    unfold first
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_iff_continuousAt.mpr fun u => (e_deriv a b N u i).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt

theorem clock_mono : Monotone (clock a b N) := by
  apply monotone_of_deriv_nonneg fun t => (clock_deriv a b N t).differentiableAt
  intro t
  rw [(clock_deriv a b N t).deriv]
  exact first_nonneg _

theorem integrating_factor (i : Fin N) :
    Antitone (fun t => Real.exp (-clock a b N t) * e (trunc a b N t) i) := by
  have h (t : ℝ) := (clock_deriv a b N t).neg.exp.fun_mul (e_deriv a b N t i)
  apply antitone_of_deriv_nonpos (fun t => (h t).differentiableAt)
  intro t
  rw [(h t).deriv]
  let z := trunc a b N t
  have hx : z.1 i ^ 2 ≤ e z i :=
    (le_add_of_nonneg_right (sq_nonneg (z.2 i))).trans (pair_le z i)
  have h1 := mul_le_mul_of_nonneg_right (rate_le z) (sq_nonneg (z.1 i))
  have h2 := mul_le_mul_of_nonneg_left hx (first_nonneg z)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (-clock a b N t)).le
  dsimp only [Pi.neg_apply]
  dsimp [z] at h3
  linarith only [h3]

/-- The initial energy in this very mode controls its later energy. -/
theorem e_le_exp {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    e (trunc a b N t) i ≤ Real.exp (clock a b N t) * e (trunc a b N 0) i := by
  have h := integrating_factor a b N i ht
  dsimp only at h
  rw [clock_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

end Kirchhoff.Weights.Galerkin
