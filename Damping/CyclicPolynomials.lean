module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Scalar polynomials on the compact frequency interval

The Bernstein approximants to a real- or complex-valued function use
polynomials over its own scalar field, evaluated at real arguments.
This gives a dense family in both the uniform and the L² norm.
-/

noncomputable section
open Polynomial Set Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace Damping.Cyclic

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Evaluate a polynomial with coefficients in the scalar field on [0,1]. -/
def onInterval : Polynomial 𝕜 →ₗ[𝕜] C(I, 𝕜) where
  toFun p := ⟨fun t => p.eval ((t : ℝ) : 𝕜), p.continuous.comp
    (RCLike.continuous_ofReal.comp continuous_subtypeVal)⟩
  map_add' p q := by ext1 t; exact eval_add
  map_smul' c p := by ext1 t; exact eval_smul c p _

theorem onInterval_dense : DenseRange (onInterval 𝕜) := by
  intro f
  refine mem_closure_of_tendsto (bernsteinApproximation_uniform f) ?_
  refine Eventually.of_forall fun n => ?_
  refine ⟨∑ i : Fin (n+1), bernsteinPolynomial 𝕜 n i * C (f (bernstein.z i)), ?_⟩
  rw [map_sum]
  ext1 t
  rw [sum_apply, bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (bernsteinPolynomial 𝕜 n i * C (f (bernstein.z i))).eval ((t : ℝ) : 𝕜) = _
  rw [eval_mul, eval_C, RCLike.real_smul_eq_coe_mul, bernstein_apply]
  simp [bernsteinPolynomial, RCLike.ofReal_mul]

variable (μ : Measure I) [IsFiniteMeasure μ]

def polyLp : Polynomial 𝕜 →ₗ[𝕜] Lp 𝕜 2 μ :=
  (ContinuousMap.toLp 2 μ 𝕜).toLinearMap.comp (onInterval 𝕜)

theorem polyLp_dense [μ.WeaklyRegular] : DenseRange (polyLp 𝕜 μ) := by
  have h : DenseRange (ContinuousMap.toLp 2 μ 𝕜 : C(I, 𝕜) →L[𝕜] Lp 𝕜 2 μ) :=
    ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 (by simp)
  exact h.comp (onInterval_dense 𝕜) (ContinuousMap.toLp 2 μ 𝕜).continuous

theorem polyLp_ae (p : Polynomial 𝕜) :
    ∀ᵐ t ∂μ, (polyLp 𝕜 μ p) t = p.eval ((t : ℝ) : 𝕜) :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ (onInterval 𝕜 p)

omit [IsFiniteMeasure μ] in
theorem lp_norm_sq (f : Lp 𝕜 2 μ) : ‖f‖^2 = ∫ t, ‖f t‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := 𝕜) f f)]
  exact integral_congr_ae <| Eventually.of_forall fun t => inner_self_eq_norm_sq _

theorem polyLp_norm_sq (p : Polynomial 𝕜) :
    ‖polyLp 𝕜 μ p‖^2 = ∫ t, ‖p.eval ((t : ℝ) : 𝕜)‖^2 ∂μ := by
  rw [lp_norm_sq]
  exact integral_congr_ae <| (polyLp_ae 𝕜 μ p).mono fun _ ht =>
    congrArg (fun z : 𝕜 => ‖z‖ ^ 2) ht

/-- The bounded multiplication operator by the real coordinate. -/
def coordinate : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2
    (ContinuousMap.toLp ∞ μ 𝕜 (onInterval 𝕜 X))

theorem coordinate_ae (f : Lp 𝕜 2 μ) :
    ∀ᵐ t ∂μ, coordinate 𝕜 μ f t = (t : ℝ) • f t := by
  let g := ContinuousMap.toLp ∞ μ 𝕜 (onInterval 𝕜 X)
  have h₁ : ∀ᵐ t ∂μ, g t = (onInterval 𝕜 X) t :=
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := 𝕜) μ (onInterval 𝕜 X)
  have h₂ : ∀ᵐ t ∂μ, coordinate 𝕜 μ f t = g t * f t :=
    (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) g f
  filter_upwards [h₁, h₂] with t ht h
  rw [h, ht, RCLike.real_smul_eq_coe_mul]
  change X.eval ((t : ℝ) : 𝕜) * f t = _
  rw [eval_X]

theorem coordinate_polyLp (p : Polynomial 𝕜) :
    coordinate 𝕜 μ (polyLp 𝕜 μ p) = polyLp 𝕜 μ (X * p) := by
  apply Lp.ext
  filter_upwards [coordinate_ae 𝕜 μ (polyLp 𝕜 μ p), polyLp_ae 𝕜 μ p,
    polyLp_ae 𝕜 μ (X * p)] with t ht h₁ h₂
  rw [ht, h₁, h₂, eval_mul, eval_X, RCLike.real_smul_eq_coe_mul]

end Damping.Cyclic
