module

public import Weights.DomainProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transferring a derivative in scale to two derivatives in space
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

private theorem kernel_partial (θ : Profile) (r : ℝ) (x y : Space d) (i : Fin d) :
    partialD i (kernel θ r x) y = (r ^ d)⁻¹ * deriv θ.f (‖y - x‖ ^ 2 / r ^ 2) *
      (2 / r ^ 2) * (y - x) i := by
  have hn := (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq).mul_const (r ^ 2)⁻¹
  have hh := (θ.smooth.differentiable (by simp) (‖y - x‖ ^ 2 * (r ^ 2)⁻¹)).hasDerivAt
  have hd := (hh.comp_hasFDerivAt y hn).const_mul ((r ^ d)⁻¹)
  unfold kernel partialD
  simp only [div_eq_mul_inv]
  refine Eq.trans (congrArg (fun D : Space d →L[ℝ] ℝ => D (dir i)) hd.fderiv) ?_
  simp [dir, EuclideanSpace.inner_single_right]
  ring

private theorem kernel_partial_primitive (θ : Profile) (r : ℝ) (x : Space d) (i : Fin d) :
    partialD i (kernel θ.primitive r x) =
      fun y => -(2 / r ^ 2) * (kernel θ r x y * (y - x) i) := by
  funext y
  rw [kernel_partial, (θ.hasDerivAt_primitive _).deriv]
  unfold kernel
  ring

private theorem kernel_partial2 (θ : Profile) (r : ℝ) (x y : Space d) (i : Fin d) :
    partialD i (partialD i (kernel θ.primitive r x)) y =
      -(2 / r ^ 2) * (kernel θ r x y + ((r ^ d)⁻¹ * deriv θ.f (‖y - x‖ ^ 2 / r ^ 2) *
        (2 / r ^ 2)) * (y - x) i ^ 2) := by
  rw [kernel_partial_primitive]
  have hf := ((kernel_smooth θ r x).differentiable (by simp) y).hasFDerivAt
  have hg := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)).sub_const (x i)
  refine Eq.trans (congrArg (fun D : Space d →L[ℝ] ℝ => D (dir i))
    ((hf.mul hg).const_mul (-(2 / r ^ 2))).fderiv) ?_
  change -(2 / r ^ 2) * (kernel θ r x y * dir i i +
    (y - x) i * partialD i (kernel θ r x) y) = _
  rw [kernel_partial]
  simp [dir]
  ring_nf
  simp

def scaleDerivative (θ : Profile) (r : ℝ) (x y : Space d) : ℝ :=
  -(r ^ d)⁻¹ / r * (d * θ.f (‖y - x‖ ^ 2 / r ^ 2) +
    deriv θ.f (‖y - x‖ ^ 2 / r ^ 2) * (2 / r ^ 2) * ‖y - x‖ ^ 2)

theorem scaleDerivative_eq (θ : Profile) (r : ℝ) (x y : Space d) :
    scaleDerivative θ r x y = -(r / 2) * negLap (kernel θ.primitive r x) y := by
  have hnorm : ∑ i, (y - x : Space d) i ^ 2 = ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  unfold negLap
  simp_rw [kernel_partial2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hnorm]
  unfold scaleDerivative kernel
  by_cases hr : r = 0
  · simp [hr]
  field_simp

private theorem derivative_scale {r : ℝ} (hr : 0 < r) (d : ℕ) :
    HasDerivAt (fun s : ℝ => (s ^ d)⁻¹) (-(r ^ d)⁻¹ / r * d) r := by
  convert ((hasDerivAt_id' r).pow d).inv (pow_ne_zero d hr.ne') using 1
  cases d with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply, Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp

theorem hasDerivAt_kernel (θ : Profile) (x y : Space d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => kernel θ s x y) (scaleDerivative θ r x y) r := by
  have hg : HasDerivAt (fun s : ℝ => ‖y - x‖ ^ 2 / s ^ 2)
      (-(2 / r ^ 2) * ‖y - x‖ ^ 2 / r) r := by
    convert (hasDerivAt_const r (‖y - x‖ ^ 2)).div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr.ne') using 1
    norm_num
    field_simp
  have hf := (θ.smooth.differentiable (by simp) (‖y - x‖ ^ 2 / r ^ 2)).hasDerivAt
  convert (derivative_scale hr d).mul (hf.comp r hg) using 1
  · rfl
  simp only [scaleDerivative, comp_apply]
  ring

theorem continuousOn_kernel (θ : Profile) (x : Space d) :
    ContinuousOn (fun p : ℝ × Space d => kernel θ p.1 x p.2) (Ioi 0 ×ˢ univ) := by
  unfold kernel
  refine ((continuous_fst.pow _).continuousOn.inv₀ ?_).mul
    (θ.smooth.continuous.comp_continuousOn
      (((continuous_snd.sub continuous_const).norm.pow _).continuousOn.div
        (continuous_fst.pow _).continuousOn ?_))
  · exact fun p hp => pow_ne_zero _ (ne_of_gt hp.1)
  · exact fun p hp => pow_ne_zero _ (ne_of_gt hp.1)

theorem continuousOn_scaleDerivative (θ : Profile) (x : Space d) :
    ContinuousOn (fun p : ℝ × Space d => scaleDerivative θ p.1 x p.2) (Ioi 0 ×ˢ univ) := by
  have hn : Continuous (fun p : ℝ × Space d => ‖p.2 - x‖ ^ 2) :=
    (continuous_snd.sub continuous_const).norm.pow _
  have hg : ContinuousOn (fun p : ℝ × Space d => ‖p.2 - x‖ ^ 2 / p.1 ^ 2)
      (Ioi 0 ×ˢ univ) :=
    hn.continuousOn.div (continuous_fst.pow _).continuousOn fun p hp => pow_ne_zero _ (ne_of_gt hp.1)
  have hd := (contDiff_infty_iff_deriv.mp θ.smooth).2.continuous
  unfold scaleDerivative
  refine ((((continuous_fst.pow _).continuousOn.inv₀ ?_).neg).div continuous_fst.continuousOn
    ?_).mul ((continuousOn_const.mul (θ.smooth.continuous.comp_continuousOn hg)).add
      (((hd.comp_continuousOn hg).mul (continuousOn_const.div
        (continuous_fst.pow _).continuousOn ?_)).mul hn.continuousOn))
  · exact fun p hp => pow_ne_zero _ (ne_of_gt hp.1)
  · exact fun p hp => ne_of_gt hp.1
  · exact fun p hp => pow_ne_zero _ (ne_of_gt hp.1)

end Kirchhoff.Weights.Domains.Radial
