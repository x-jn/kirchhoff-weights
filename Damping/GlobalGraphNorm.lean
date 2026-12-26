module

public import Damping.GlobalGraphLift
public import Damping.CyclicMeasure

@[expose] public section

/-!
# Graph distances and scalar measures

The strain of a trajectory and the squared distance in its graph
space depend on the scalar spectral measures of Hilbert vectors.
This description does not need a common realization of two spectra.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
    {ω : Y → ℝ} {x z x' z' : H} {u v u' v' : Y → 𝕜}

theorem strain_eq_integral (hω : Measurable ω) (hx : ⇑(U x) =ᵐ[ν] u) :
    Local.strain ν ω u = ∫ r, r ^ 2 ∂scalarMeasure U ω x := by
  rw [scalarMeasure_integral U ω x hω (F := fun r => r ^ 2) (measurable_id.pow_const 2)]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

private theorem size_eq (r : ℝ) (x z : 𝕜) :
    ‖x‖ ^ 2 + Local.density r x z =
      ‖x‖ ^ 2 * (1 + (1 + r) * r ^ 2) + ‖z‖ ^ 2 * (1 + r) := by
  rw [Local.density, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem coord_sub (hx : ⇑(U x) =ᵐ[ν] u) (hx' : ⇑(U x') =ᵐ[ν] u') :
    ⇑(U (x-x')) =ᵐ[ν] fun y => u y - u' y := by
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (hx.sub hx')

theorem graph_eq_integral (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u v) (hd' : Local.InDomain ν ω u' v')
    (hx : ⇑(U x) =ᵐ[ν] u) (hz : ⇑(U z) =ᵐ[ν] v)
    (hx' : ⇑(U x') =ᵐ[ν] u') (hz' : ⇑(U z') =ᵐ[ν] v') :
    (∫ y, ‖u y - u' y‖ ^ 2 + Local.density (ω y) (u y - u' y) (v y - v' y) ∂ν) =
      (∫ r, 1 + (1 + r) * r ^ 2 ∂scalarMeasure U ω (x-x')) +
      (∫ r, 1 + r ∂scalarMeasure U ω (z-z')) := by
  let f (r : ℝ) := 1 + (1+r) * r^2
  let g (r : ℝ) := 1 + r
  have hf : Measurable f := measurable_const.add
    ((measurable_const.add measurable_id).mul (measurable_id.pow_const 2))
  have hg : Measurable g := measurable_const.add measurable_id
  let F (y : Y) := ‖U (x-x') y‖ ^ 2 * f (ω y)
  let G (y : Y) := ‖U (z-z') y‖ ^ 2 * g (ω y)
  have hf₀ (y : Y) : 0 ≤ F y := by
    have := hω y
    unfold F f
    positivity
  have hg₀ (y : Y) : 0 ≤ G y := by
    have := hω y
    unfold G g
    positivity
  have he : (fun y => ‖u y - u' y‖ ^ 2 +
      Local.density (ω y) (u y - u' y) (v y - v' y)) =ᵐ[ν] fun y => F y + G y := by
    filter_upwards [coord_sub hx hx', coord_sub hz hz'] with y hy hy'
    unfold F G
    rw [hy,hy']
    exact size_eq _ _ _
  have hi := (Local.Regularity.integrable_graph_diff hd hd' hω hmω).congr he
  have hiF : Integrable F ν := by
    refine hi.mono' (((Lp.aestronglyMeasurable _).norm.pow 2).mul
      (hf.comp hmω).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ y)]
    exact le_add_of_nonneg_right (hg₀ y)
  have hiG : Integrable G ν := by
    refine hi.mono' (((Lp.aestronglyMeasurable _).norm.pow 2).mul
      (hg.comp hmω).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ y)]
    exact le_add_of_nonneg_left (hf₀ y)
  rw [integral_congr_ae he, integral_add hiF hiG]
  exact congrArg₂ (· + ·) (scalarMeasure_integral U ω (x-x') hmω hf).symm
    (scalarMeasure_integral U ω (z-z') hmω hg).symm

end Damping.Spectral
