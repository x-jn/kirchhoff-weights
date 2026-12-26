module

public import Weights.ChartWeakFlux
public import Weights.ChartWeakMeasure

/-!
# The weak gradient identity in a chart

All support conditions are on the scalar test. The differentiated
function need only be smooth on the open chart, and the measure need
only have the specified density there.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {G : Space d → Space d →L[ℝ] Space d}
  {ρ F : Space d → ℝ} {ν : Measure (Space d)}

private theorem test_mul_integrable (ho : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (φ : Test V) : Integrable (fun y => φ.f y * F y) volume :=
  (mul_contDiffOn ho φ.smooth hF φ.inside).continuous.integrable_of_hasCompactSupport
    (φ.compact.mul_right (f' := F))

private theorem test_partial_integrable (ho : IsOpen V) (hF : ContDiffOn ℝ ∞ F V)
    (φ : Test V) (j : Fin d) :
    Integrable (fun y => φ.f y * partialD j F y) volume :=
  test_mul_integrable ho ((hF.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := dir j))) φ

theorem test_by_parts (ho : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) (φ : Test V) (j : Fin d) :
    (∫ y, φ.f y * partialD j F y) = -(∫ y, (φ.der j).f y * F y) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := φ.f) (g := F) (v := dir j)
    (test_mul_integrable ho hF (φ.der j)) (test_partial_integrable ho hF φ j)
    (test_mul_integrable ho hF φ)
    (fun x _ => φ.smooth.differentiable (by simp) x)
    (fun x hx => (hF.contDiffAt (ho.mem_nhds (φ.inside hx))).differentiableAt (by simp))

/-- Both pairings are integrable, and the boundary term vanishes. -/
theorem chart_by_parts_integrable (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hF : ContDiffOn ℝ ∞ F V) (i : Fin d) (φ : Test V) :
    Integrable (fun y => φ.f y * ⟪G y (dir i), _root_.gradient F y⟫) ν ∧
    Integrable (fun y => F y * divergenceTest G ρ i φ.f y) ν ∧
    (∫ y, φ.f y * ⟪G y (dir i), _root_.gradient F y⟫ ∂ν) =
      -(∫ y, F y * divergenceTest G ρ i φ.f y ∂ν) := by
  let A (y : Space d) := φ.f y * ⟪G y (dir i), _root_.gradient F y⟫
  let B (y : Space d) := F y * divergenceTest G ρ i φ.f y
  have hA (y : Space d) (hy : y ∉ V) : A y = 0 := by
    unfold A
    rw [image_eq_zero_of_notMem_tsupport (mt (@φ.inside y) hy), zero_mul]
  have hB (y : Space d) (hy : y ∉ V) : B y = 0 := by
    have ht : y ∉ tsupport (divergenceTest G ρ i φ.f) :=
      mt (fun h => φ.inside (divergenceTest_support G ρ i φ.f h)) hy
    unfold B
    rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
  let η (j : Fin d) := columnFlux ho hG hρ i j φ
  let U (j : Fin d) (y : Space d) := (η j).f y * partialD j F y
  let W (j : Fin d) (y : Space d) := ((η j).der j).f y * F y
  have hU (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (U j) volume :=
    test_partial_integrable ho hF (η j) j
  have hW (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (W j) volume :=
    test_mul_integrable ho hF ((η j).der j)
  have h₁ : (fun y => ρ y * A y) = (fun y => ∑ j, U j y) :=
    funext (density_gradient ho hG hρ F i φ)
  have h₂ : (fun y => ρ y * B y) = (fun y => ∑ j, W j y) := by
    funext y
    unfold B
    rw [mul_comm (F y), ← mul_assoc, density_divergenceTest ho hG hρ hp i φ y]
    exact Finset.sum_mul _ _ _
  refine ⟨(chart_integrable_density_iff ho hρ.continuousOn hp hν A hA).mpr ?_,
    (chart_integrable_density_iff ho hρ.continuousOn hp hν B hB).mpr ?_, ?_⟩
  · rw [h₁]
    exact integrable_finsetSum _ hU
  · rw [h₂]
    exact integrable_finsetSum _ hW
  · change (∫ y, A y ∂ν) = -(∫ y, B y ∂ν)
    rw [chart_integral_density ho hρ.continuousOn hp hν A hA,
      chart_integral_density ho hρ.continuousOn hp hν B hB, h₁, h₂,
      integral_finsetSum _ hU, integral_finsetSum _ hW, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => test_by_parts ho hF (η j) j

/-- The local weak identity for a smooth representative. -/
theorem chart_by_parts (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (hF : ContDiffOn ℝ ∞ F V) (i : Fin d) (φ : Test V) :
    (∫ y, φ.f y * ⟪G y (dir i), _root_.gradient F y⟫ ∂ν) =
      -(∫ y, F y * divergenceTest G ρ i φ.f y ∂ν) :=
  (chart_by_parts_integrable ho hG hρ hp hν hF i φ).2.2

end Kirchhoff.Weights.Domains.Chart
