module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Polynomial estimates for a positive contraction on a real Hilbert space

For a fixed polynomial and vector, compress to the finite span of the
iterates needed to evaluate that polynomial. Diagonalization of the
compression gives the uniform estimate on the original space.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open Polynomial
open scoped InnerProductSpace Polynomial unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real quadratic form bounds defining a self-adjoint positive contraction. -/
structure IsUnitOperator (T : E →L[ℝ] E) : Prop where
  symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
  nonneg : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ
  upper : ∀ x, ⟪T x, x⟫_ℝ ≤ ‖x‖ ^ 2

namespace IsUnitOperator

variable {T : E →L[ℝ] E}

theorem poly_symm (h : IsUnitOperator T) (p : ℝ[X]) (x y : E) :
    ⟪aeval T p x, y⟫_ℝ = ⟪x, aeval T p y⟫_ℝ := by
  induction p using Polynomial.induction_on generalizing x y with
  | C a =>
    rw [aeval_C, ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.algebraMap_apply,
      real_inner_smul_left, real_inner_smul_right]
  | add p q hp hq =>
    rw [map_add]
    change ⟪aeval T p x + aeval T q x, y⟫_ℝ = ⟪x, aeval T p y + aeval T q y⟫_ℝ
    rw [inner_add_left, inner_add_right, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    change ⟪aeval T (C a * X ^ n) (T x), y⟫_ℝ =
      ⟪x, (aeval T (C a * X ^ n) * T) y⟫_ℝ
    have hh : aeval T (C a * X ^ n) * T = T * aeval T (C a * X ^ n) := by
      have hh' := congrArg (aeval T) (mul_comm (C a * X ^ n) X)
      rwa [map_mul (aeval T) _ X, map_mul (aeval T) X _, aeval_X] at hh'
    rw [ih, h.symm, hh]
    rfl

private theorem poly_eigen (h : IsUnitOperator T) {v : E} {d : ℝ} (hv : T v = d • v)
    (p : ℝ[X]) (x : E) : ⟪v, aeval T p x⟫_ℝ = p.eval d * ⟪v, x⟫_ℝ := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, ContinuousLinearMap.algebraMap_apply, real_inner_smul_right, eval_C]
  | add p q hp hq =>
    rw [map_add, eval_add, add_mul]
    change ⟪v, aeval T p x + aeval T q x⟫_ℝ = _
    rw [inner_add_right, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, eval_mul, eval_X]
    change ⟪v, T (aeval T (C a * X ^ n) x)⟫_ℝ = _
    rw [← h.symm, hv, real_inner_smul_left, ih, mul_assoc]

private theorem norm_sq_expansion {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x, sq]

private theorem finite_bound [FiniteDimensional ℝ E] (h : IsUnitOperator T)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ t ∈ I, |p.eval t| ≤ M) (x : E) :
    ‖aeval T p x‖ ≤ M * ‖x‖ := by
  have hs : T.toLinearMap.IsSymmetric := h.symm
  let b := hs.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let d := hs.eigenvalues (n := Module.finrank ℝ E) rfl
  have he (i : Fin (Module.finrank ℝ E)) : T (b i) = d i • b i := by
    exact hs.apply_eigenvectorBasis rfl i
  have hd (i : Fin (Module.finrank ℝ E)) : d i ∈ I := by
    have ha := h.nonneg (b i)
    have hb := h.upper (b i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one,
      one_pow, mul_one] at ha hb
    exact ⟨ha, hb⟩
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [mul_pow, norm_sq_expansion b, norm_sq_expansion b x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.poly_eigen (he i), mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hp _ (hd i)) 2

variable (T) (V : Submodule ℝ E) [FiniteDimensional ℝ V]

private def compression : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp (T.comp V.subtypeL)

private theorem compressed {T : E →L[ℝ] E} (h : IsUnitOperator T) :
    IsUnitOperator (compression T V) where
  symm u v := by
    change ⟪V.orthogonalProjectionOnto (T u), v⟫_ℝ = ⟪u, V.orthogonalProjectionOnto (T v)⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, h.symm]
  nonneg u := by
    change 0 ≤ ⟪V.orthogonalProjectionOnto (T u), u⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact h.nonneg u
  upper u := by
    change ⟪V.orthogonalProjectionOnto (T u), u⟫_ℝ ≤ ‖(u : E)‖ ^ 2
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact h.upper u

private theorem project_eq (y : E) (hy : y ∈ V) :
    (V.orthogonalProjectionOnto y : E) = y := by
  suffices V.orthogonalProjectionOnto y = ⟨y, hy⟩ by exact congrArg Subtype.val this
  apply ext_inner_right ℝ
  intro v
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rfl

private theorem iterate_eq (x : V) (n : ℕ)
    (hx : ∀ k, k ≤ n → (T ^ k) (x : E) ∈ V) :
    ((compression T V ^ n) x : E) = (T ^ n) (x : E) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    have hz := hx (n + 1) le_rfl
    rw [pow_succ'] at hz
    rw [pow_succ', pow_succ']
    change (V.orthogonalProjectionOnto (T ((compression T V ^ n) x)) : E) =
      T ((T ^ n) (x : E))
    rw [ih fun k hk => hx k (Nat.le_succ_of_le hk)]
    exact project_eq V _ hz

private theorem sum_apply (s : Finset ℕ) (F : ℕ → E →L[ℝ] E) (x : E) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private theorem poly_eq (x : V) (p : ℝ[X])
    (hx : ∀ k, k ≤ p.natDegree → (T ^ k) (x : E) ∈ V) :
    (aeval (compression T V) p x : E) = aeval T p (x : E) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply]
  change V.subtype (∑ i ∈ Finset.range (p.natDegree + 1),
    p.coeff i • (compression T V ^ i) x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := iterate_eq T V x i (fun k hk => hx k (hk.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  exact congrArg (fun y : E => p.coeff i • y) he

/-- Finite compression yields the real polynomial functional calculus bound. -/
theorem poly_bound {T : E →L[ℝ] E} (h : IsUnitOperator T)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ t ∈ I, |p.eval t| ≤ M) :
    ‖aeval T p‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  let s := (Finset.range (p.natDegree + 1) : Set ℕ)
  let S := (fun k : ℕ => (T ^ k) x) '' s
  let V := Submodule.span ℝ S
  have hs : S.Finite := (Finset.finite_toSet _).image _
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hs
  have hmem (k : ℕ) (hk : k ≤ p.natDegree) : (T ^ k) x ∈ V :=
    Submodule.subset_span ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hx : x ∈ V := by simpa using hmem 0 (Nat.zero_le _)
  let y : V := ⟨x, hx⟩
  have he : (aeval (compression T V) p y : E) = aeval T p x :=
    poly_eq T V y p hmem
  rw [← he]
  exact (compressed V h).finite_bound p hM hp y

end IsUnitOperator

end Kirchhoff.Weights
