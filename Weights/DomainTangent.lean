module

public import Weights.ChartTangentFrame
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Scalar derivatives in tangent coordinates
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


open Bundle
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]

local notation "𝓔" => 𝓘(ℝ, Space d)

set_option backward.isDefEq.respectTransparency false in
theorem scalar_derivative_symm {F : M → ℝ} (hF : ContMDiff 𝓔 𝓘(ℝ, ℝ) ∞ F)
    (i : M) {y : Space d} (hy : y ∈ (coords d i).target) (v : Space d) :
    fderiv ℝ (inCoords d i F) y v =
      (mfderiv 𝓔 𝓘(ℝ, ℝ) F ((coords d i).symm y)
        (chartTangent i ((coords d i).symm y) v) : ℝ) := by
  have hx : MDifferentiableAt 𝓔 𝓔 (coords d i).symm y :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hy
  have he := mfderiv_comp y (hF.mdifferentiable (by simp) _) hx
  rw [mfderiv_eq_fderiv] at he
  rw [chartTangent_mfderiv i hy]
  exact DFunLike.congr_fun he v

set_option backward.isDefEq.respectTransparency false in
theorem scalar_derivative {F : M → ℝ} (hF : ContMDiff 𝓔 𝓘(ℝ, ℝ) ∞ F)
    (i p : M) (hp : p ∈ (coords d i).source) (v : Space d) :
    fderiv ℝ (inCoords d i F) (coords d i p) v =
      (mfderiv 𝓔 𝓘(ℝ, ℝ) F p (chartTangent i p v) : ℝ) := by
  have he := scalar_derivative_symm hF i ((coords d i).map_source hp) v
  rw [(coords d i).left_inv hp] at he
  exact he

end Kirchhoff.Weights.Domains.Chart
