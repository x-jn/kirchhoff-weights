module

public import Weights.ChartWeakBasic
import Mathlib.Tactic.Ring

/-!
# Compactly supported coordinate fluxes

A density factor converts the chart divergence to the ordinary sum of
partial derivatives. The equality is global because all fluxes vanish
off the support of the test function.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {x : Space d}
  {G : Space d → Space d →L[ℝ] Space d} {ρ : Space d → ℝ}

/-- A coordinate of the density times the tested column field. -/
def columnFlux (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (i j : Fin d) (φ : Test V) : Test V where
  f := φ.f * (fun y => ρ y * G y (dir i) j)
  smooth := mul_contDiffOn ho φ.smooth (hρ.mul (column_smooth hG i j)) φ.inside
  compact := φ.compact.mul_right
  inside := tsupport_mul_subset_left.trans φ.inside

theorem inner_gradient_coordinates (v : Space d) (F : Space d → ℝ) (x : Space d) :
    ⟪v, _root_.gradient F x⟫ = ∑ j, v j * partialD j F x := by
  have h (j : Fin d) : _root_.gradient F x j = partialD j F x := by
    rw [partialD, ← inner_gradient_left, dir, EuclideanSpace.inner_single_right]
    simp
  rw [real_inner_comm, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, h]

theorem density_gradient (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (F : Space d → ℝ) (i : Fin d) (φ : Test V) (x : Space d) :
    ρ x * (φ.f x * ⟪G x (dir i), _root_.gradient F x⟫) =
      ∑ j, (columnFlux ho hG hρ i j φ).f x * partialD j F x := by
  rw [inner_gradient_coordinates, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [columnFlux, Pi.mul_apply]
  ring

private theorem columnFlux_deriv (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (i j : Fin d) (φ : Test V) (hx : x ∈ V) :
    partialD j (columnFlux ho hG hρ i j φ).f x =
      φ.f x * partialD j (fun y => ρ y * G y (dir i) j) x +
        (ρ x * G x (dir i) j) * partialD j φ.f x := by
  have h := ((hρ.mul (column_smooth hG i j)).contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)
  simp only [columnFlux, partialD]
  rw [fderiv_mul (φ.smooth.differentiable (by simp) x) h]
  rfl

theorem density_divergenceTest (ho : IsOpen V) (hG : ContDiffOn ℝ ∞ G V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hp : ∀ y ∈ V, 0 < ρ y) (i : Fin d) (φ : Test V)
    (x : Space d) :
    ρ x * divergenceTest G ρ i φ.f x =
      ∑ j, partialD j (columnFlux ho hG hρ i j φ).f x := by
  by_cases hx : x ∈ V
  · rw [divergenceTest, driftField_apply, mul_add, ← mul_assoc, mul_div_cancel₀ _ (hp _ hx).ne',
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [columnFlux_deriv ho hG hρ i j φ hx]
    ring
  · have he (η : Test V) : η.f x = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@η.inside x) hx)
    have hd : divergenceTest G ρ i φ.f x = 0 :=
      he (divergenceTestImage ho hG hρ hp i φ)
    rw [hd, mul_zero]
    exact (Finset.sum_eq_zero (fun j _ => he ((columnFlux ho hG hρ i j φ).der j))).symm

end Kirchhoff.Weights.Domains.Chart
