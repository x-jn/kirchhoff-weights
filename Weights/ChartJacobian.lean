module

public import Weights.DomainRiemannianVolume
import Mathlib.Tactic.Ring

/-!
# The absolute Jacobian of a cometric transition

The chart transformation law for cotangent vectors determines the
transformation law for the volume density. Positive definiteness in the
target chart rules out a singular Jacobian. No orientation or additional
hypothesis on the determinant of a transition is required.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Cometric

variable {d : ℕ}

private theorem det_real_adjoint (D : Space d →L[ℝ] Space d) :
    LinearMap.det D.adjoint.toLinearMap = LinearMap.det D.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, LinearMap.det_toMatrix,
    star_trivial]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M) (i j : M) (y : Space d)
  (hy : y ∈ (coords d i).target)
  (hp : (coords d i).symm y ∈ (coords d j).source)

include hy hp

/-- The cometric in the new coordinates is D G Dᵀ, with D the derivative
of the change from chart i to chart j. -/
theorem cometric_change :
    g.G j («change» i j y) =
      (fderiv ℝ («change» i j) y) ∘L g.G i y ∘L (fderiv ℝ («change» i j) y).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  have h := g.transition j i ((coords d i).symm y) hp ((coords d i).map_target hy) u v
  dsimp only at h
  rw [(coords d i).right_inv hy] at h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right (fderiv ℝ («change» i j) y)]
  exact h.symm

theorem cometric_det_change :
    LinearMap.det (g.G j («change» i j y)).toLinearMap =
      LinearMap.det (fderiv ℝ («change» i j) y).toLinearMap ^ 2 *
        LinearMap.det (g.G i y).toLinearMap := by
  rw [g.cometric_change i j y hy hp]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_real_adjoint]
  ring

include g in
theorem change_det_ne_zero :
    LinearMap.det (fderiv ℝ («change» i j) y).toLinearMap ≠ 0 := by
  have h := g.cometric_det_change i j y hy hp
  have hpos : 0 < LinearMap.det (g.G j («change» i j y)).toLinearMap :=
    cometric_det_pos (g.pos j _ ((coords d j).map_source hp))
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  exact hpos.ne' h

/-- Invariance of the Riemannian density, including on overlaps where
the coordinate change reverses orientation. -/
theorem density_change :
    g.ρ i y = |LinearMap.det (fderiv ℝ («change» i j) y).toLinearMap| *
      g.ρ j («change» i j y) := by
  have h := (abs_pos.mpr (g.change_det_ne_zero i j y hy hp)).ne'
  simp only [ρ, density]
  rw [g.cometric_det_change i j y hy hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The same identity for the nonnegative weights used in a change of
variables under a lower integral. -/
theorem ofReal_density_change :
    ENNReal.ofReal (g.ρ i y) =
      ENNReal.ofReal |LinearMap.det (fderiv ℝ («change» i j) y).toLinearMap| *
        ENNReal.ofReal (g.ρ j («change» i j y)) := by
  rw [g.density_change i j y hy hp, ENNReal.ofReal_mul (abs_nonneg _)]

end Kirchhoff.Weights.Domains.Chart.Cometric
