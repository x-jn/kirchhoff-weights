module

public import Weights.DomainRadial
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Iterated radial primitives and their compactly supported test functions

The scaled kernels use the same power of the radius at every level. This
makes the successive averages telescope under the negative Laplacian.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)}

def cutoff : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def base : Profile where
  f := cutoff
  smooth := cutoff.contDiff
  vanish := by
    intro s hs
    apply cutoff.zero_of_le_dist
    change 1 ≤ dist s 0
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < s)]
    exact hs

theorem base_nonneg (s : ℝ) (_hs : 0 ≤ s) : 0 ≤ base.f s := cutoff.nonneg

theorem base_zero : base.f 0 = 1 :=
  cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self cutoff.rIn_pos.le)

theorem Profile.hasDerivAt_integral (θ : Profile) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in u..1, θ.f t) (-θ.f s) s :=
  intervalIntegral.integral_hasDerivAt_left (θ.smooth.continuous.intervalIntegrable _ _)
    (θ.smooth.continuous.stronglyMeasurableAtFilter _ _) θ.smooth.continuous.continuousAt

def Profile.primitive (θ : Profile) : Profile where
  f := fun s => ∫ t in s..1, θ.f t
  smooth := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (θ.hasDerivAt_integral s).differentiableAt, ?_⟩
    rw [show deriv (fun s => ∫ t in s..1, θ.f t) = -θ.f from
      funext fun s => (θ.hasDerivAt_integral s).deriv]
    exact θ.smooth.neg
  vanish := by
    intro s hs
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rw [uIcc_of_ge hs]
    exact fun t ht => θ.vanish t ht.1

theorem Profile.hasDerivAt_primitive (θ : Profile) (s : ℝ) :
    HasDerivAt θ.primitive.f (-θ.f s) s := θ.hasDerivAt_integral s

def profile : ℕ → Profile
  | 0 => base
  | n+1 => (profile n).primitive

theorem kernel_smooth (θ : Profile) (r : ℝ) (x : Space d) :
    ContDiff ℝ ∞ (kernel θ r x) :=
  contDiff_const.mul (θ.smooth.comp
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))

theorem kernel_zero (θ : Profile) {r : ℝ} (hr : 0 < r) (x y : Space d)
    (h : r ≤ ‖y - x‖) : kernel θ r x y = 0 := by
  unfold kernel
  rw [θ.vanish _ ((one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le h 2)), mul_zero]

theorem kernel_support (θ : Profile) {r : ℝ} (hr : 0 < r) (x : Space d) :
    tsupport (kernel θ r x) ⊆ Metric.closedBall x r := by
  refine closure_minimal (support_subset_iff'.mpr ?_) Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  exact kernel_zero θ hr x y (le_of_not_ge hy)

def test (θ : Profile) {r : ℝ} (hr : 0 < r) {x : Space d}
    (hx : Metric.closedBall x r ⊆ Ω) : Test Ω where
  f := kernel θ r x
  smooth := kernel_smooth θ r x
  compact := (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
    (kernel_support θ hr x)
  inside := (kernel_support θ hr x).trans hx

end Kirchhoff.Weights.Domains.Radial
