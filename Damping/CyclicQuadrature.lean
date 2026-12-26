module

public import Damping.CyclicCompression
public import Damping.CyclicLimit
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Spectral quadrature for a positive contraction

To compute a polynomial moment of degree bounded by `n` we work in
the Krylov space of order `n`. The resulting quadrature nodes lie in
the fixed compact interval [0,1]. This argument works over both ℝ and ℂ.
-/

noncomputable section
open Set Filter Polynomial MeasureTheory
open scoped InnerProductSpace

namespace Damping.Cyclic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {R : H →L[𝕜] H}

section Finite

variable [FiniteDimensional 𝕜 H] (hR : R.IsPositive)
  {d : ℕ} (hd : Module.finrank 𝕜 H = d)

/-- Each eigenvalue of a positive contraction belongs to the unit interval. -/
theorem eigen_bounds (hc : ∀ y, ‖R y‖ ≤ ‖y‖) (i : Fin d) :
    hR.toLinearMap.isSymmetric.eigenvalues hd i ∈ Icc (0 : ℝ) 1 := by
  let h := hR.toLinearMap.isSymmetric
  have hp := hR.toLinearMap.nonneg_eigenvalues hd i
  refine ⟨hp, ?_⟩
  have hi : ‖R.toLinearMap (h.eigenvectorBasis hd i)‖ ≤ ‖h.eigenvectorBasis hd i‖ :=
    hc _
  rw [h.apply_eigenvectorBasis, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg hp, OrthonormalBasis.norm_eq_one, mul_one] at hi
  exact hi

theorem coordinate_power (i : Fin d) (v : H) (k : ℕ) :
    (hR.toLinearMap.isSymmetric.eigenvectorBasis hd).repr ((R.toLinearMap ^ k) v) i =
      (hR.toLinearMap.isSymmetric.eigenvalues hd i : 𝕜) ^ k *
        (hR.toLinearMap.isSymmetric.eigenvectorBasis hd).repr v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      hR.toLinearMap.isSymmetric.eigenvectorBasis_apply_self_apply, ih, pow_succ', mul_assoc]

theorem coordinate_polynomial (i : Fin d) (v : H) (p : Polynomial 𝕜) :
    (hR.toLinearMap.isSymmetric.eigenvectorBasis hd).repr (orbit R v p) i =
      p.eval (hR.toLinearMap.isSymmetric.eigenvalues hd i : 𝕜) *
        (hR.toLinearMap.isSymmetric.eigenvectorBasis hd).repr v i := by
  let e := hR.toLinearMap.isSymmetric.eigenvectorBasis hd
  change e.repr (aeval R.toLinearMap p v) i = _
  rw [aeval_eq_sum_range, eval_eq_sum_range, LinearMap.sum_apply, e.repr_apply_apply, inner_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, inner_smul_right, ← e.repr_apply_apply,
    coordinate_power hR hd, mul_assoc]

theorem finite_quadrature (v : H) (hc : ∀ y, ‖R y‖ ≤ ‖y‖) (hR : R.IsPositive) :
    ∃ (r : Fin (Module.finrank 𝕜 H) → Icc (0 : ℝ) 1)
      (w : Fin (Module.finrank 𝕜 H) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = ‖v‖^2 ∧
      ∀ p : Polynomial 𝕜, ∑ i, w i * ‖p.eval ((r i : ℝ) : 𝕜)‖^2 =
        ‖orbit R v p‖^2 := by
  let h := hR.toLinearMap.isSymmetric
  let e := h.eigenvectorBasis (n := Module.finrank 𝕜 H) rfl
  let r := fun i => (⟨h.eigenvalues rfl i, eigen_bounds hR rfl hc i⟩ : Icc (0 : ℝ) 1)
  let w := fun i => ‖e.repr v i‖^2
  have parseval (z : H) : ∑ i, ‖e.repr z i‖^2 = ‖z‖^2 := by
    simpa only [e.repr_apply_apply] using e.sum_sq_norm_inner_right z
  refine ⟨r, w, fun i => sq_nonneg _, parseval v, ?_⟩
  intro p
  rw [← parseval (orbit R v p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖e.repr v i‖^2 * ‖p.eval (h.eigenvalues rfl i : 𝕜)‖^2 = ‖e.repr (orbit R v p) i‖^2
  rw [coordinate_polynomial hR rfl, norm_mul, mul_pow, mul_comm]

end Finite

theorem order_quadrature (x : H) (hR : R.IsPositive) (hc : ‖R‖ ≤ 1) (n : ℕ) :
    ∃ (r : Fin (Module.finrank 𝕜 (krylov R x n)) → Icc (0 : ℝ) 1)
      (w : Fin (Module.finrank 𝕜 (krylov R x n)) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = ‖x‖^2 ∧
      ∀ p : Polynomial 𝕜, p.natDegree ≤ n →
        ∑ i, w i * ‖p.eval ((r i : ℝ) : 𝕜)‖^2 = ‖orbit R x p‖^2 := by
  let S := krylov R x n
  let v : S := ⟨x, mem_krylov R x n⟩
  obtain ⟨r, w, hw, hm, h⟩ := finite_quadrature v
    (compression_contraction R hc S) (compression_pos R hR S)
  refine ⟨r, w, hw, hm, fun p hp => ?_⟩
  rw [h, ← compression_polynomial R x n p hp]
  rfl

/-- Scalar cyclic spectral measure with exact polynomial norm moments. -/
theorem exists_measure (x : H) (hR : R.IsPositive) (hc : ‖R‖ ≤ 1) :
    ∃ μ : Measure (Icc (0 : ℝ) 1), IsFiniteMeasure μ ∧ μ.Regular ∧
      ∀ p : Polynomial 𝕜, (∫ t, ‖p.eval ((t : ℝ) : 𝕜)‖^2 ∂μ) = ‖orbit R x p‖^2 := by
  choose r w hw hm hp using order_quadrature x hR hc
  obtain ⟨μ, hfin, hreg, hint⟩ := quadrature_measure r w hw hm
  refine ⟨μ, hfin, hreg, fun p => hint _ ?_ _ ?_⟩
  · exact ((p.continuous.comp
      (RCLike.continuous_ofReal.comp continuous_subtypeVal)).norm.pow 2)
  · filter_upwards [eventually_ge_atTop p.natDegree] with n hn
    exact hp n p hn

end Damping.Cyclic
