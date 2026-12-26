module

public import Weights.DomainCalculus
public import Weights.DomainIsometry
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Scalar spectral measures and cyclic isometries over the reals

Riesz–Markov–Kakutani applied to the constructed positive functional
produces a finite Borel measure for every vector. Its L² space embeds
isometrically into the original Hilbert space, sending continuous functions
to their action under the functional calculus.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.IsUnitOperator

open MeasureTheory
open scoped InnerProductSpace unitInterval CompactlySupported ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}

def scalarFunctional (h : IsUnitOperator T) (x : E) : C_c(I, ℝ) →ₚ[ℝ] ℝ where
  toFun f := ⟪h.calculus f.toContinuousMap x, x⟫_ℝ
  map_add' f g := by
    change ⟪h.calculus (f.toContinuousMap + g.toContinuousMap) x, x⟫_ℝ = _
    rw [map_add]
    exact inner_add_left _ _ _
  map_smul' a f := by
    change ⟪h.calculus (a • f.toContinuousMap) x, x⟫_ℝ =
      a * ⟪h.calculus f.toContinuousMap x, x⟫_ℝ
    rw [map_smul]
    exact real_inner_smul_left _ _ _
  monotone' := fun _ _ hfg => h.calculus_mono hfg x

/-- The finite scalar measure of a real positive contraction at a vector. -/
def scalarMeasure (h : IsUnitOperator T) (x : E) : Measure I :=
  RealRMK.rieszMeasure (h.scalarFunctional x)

instance (h : IsUnitOperator T) (x : E) : IsFiniteMeasure (h.scalarMeasure x) := by
  unfold scalarMeasure
  infer_instance

theorem integral_scalarMeasure (h : IsUnitOperator T) (x : E) (f : C(I, ℝ)) :
    ∫ t, f t ∂h.scalarMeasure x = ⟪h.calculus f x, x⟫_ℝ :=
  RealRMK.integral_rieszMeasure (h.scalarFunctional x)
    ⟨f, HasCompactSupport.of_compactSpace _⟩

theorem integral_square (h : IsUnitOperator T) (x : E) (f : C(I, ℝ)) :
    ∫ t, (f t) ^ 2 ∂h.scalarMeasure x = ‖h.calculus f x‖ ^ 2 := by
  rw [h.calculus_norm_sq]
  exact h.integral_scalarMeasure x (f ^ 2)

theorem scalarMeasure_univ (h : IsUnitOperator T) (x : E) :
    (h.scalarMeasure x).real Set.univ = ‖x‖ ^ 2 := by
  have he := h.integral_scalarMeasure x (ContinuousMap.const I 1)
  rw [h.calculus_const, one_smul, real_inner_self_eq_norm_sq] at he
  change ∫ _ : I, (1 : ℝ) ∂h.scalarMeasure x = _ at he
  rwa [integral_const, smul_eq_mul, mul_one] at he

theorem scalarMeasure_probability (h : IsUnitOperator T) {x : E} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (h.scalarMeasure x) where
  measure_univ := by
    have he := h.scalarMeasure_univ x
    rw [hx, one_pow, Measure.real_def] at he
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), he, ENNReal.ofReal_one]

theorem scalarMeasure_unique (h : IsUnitOperator T) (x : E) (ν : Measure I)
    [IsFiniteMeasure ν] (he : ∀ f : C(I, ℝ), ∫ t, f t ∂ν = ⟪h.calculus f x, x⟫_ℝ) :
    ν = h.scalarMeasure x := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (he f.toContinuousMap).trans (h.integral_scalarMeasure x f.toContinuousMap).symm

def continuousL2 (μ : Measure I) [IsFiniteMeasure μ] :
    C(I, ℝ) →ₗ[ℝ] Lp ℝ 2 μ := (ContinuousMap.toLp 2 μ ℝ).toLinearMap

theorem continuousL2_dense (μ : Measure I) [IsFiniteMeasure μ] :
    DenseRange (continuousL2 μ) :=
  ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

def evalAt (h : IsUnitOperator T) (x : E) : C(I, ℝ) →ₗ[ℝ] E where
  toFun f := h.calculus f x
  map_add' f g := by rw [map_add]; rfl
  map_smul' a f := by rw [map_smul]; rfl

theorem evalAt_norm (h : IsUnitOperator T) (x : E) (f : C(I, ℝ)) :
    ‖h.evalAt x f‖ = ‖continuousL2 (h.scalarMeasure x) f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖h.calculus f x‖ ^ 2 = ‖ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ f‖ ^ 2
  rw [← h.integral_square, ← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp [sq]

/-- The real cyclic representation of the scalar L² space. -/
def cyclic (h : IsUnitOperator T) (x : E) : Lp ℝ 2 (h.scalarMeasure x) →ₗᵢ[ℝ] E :=
  DenseIsometry.extend (continuousL2_dense (h.scalarMeasure x)) (h.evalAt_norm x)

@[simp] theorem cyclic_continuous (h : IsUnitOperator T) (x : E) (f : C(I, ℝ)) :
    h.cyclic x (ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ f) = h.calculus f x :=
  DenseIsometry.extend_apply (continuousL2_dense (h.scalarMeasure x)) (h.evalAt_norm x) f

theorem cyclic_one (h : IsUnitOperator T) (x : E) :
    h.cyclic x (ContinuousMap.toLp 2 (h.scalarMeasure x) ℝ (ContinuousMap.const I 1)) = x := by
  rw [h.cyclic_continuous, h.calculus_const, one_smul]

end Kirchhoff.Weights.IsUnitOperator
