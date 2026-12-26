module

public import Weights.DomainProfile

/-!
# Passing the time derivative through a fixed radial average

Only differentiability of the curve in L² is needed. In particular
the time derivative may be taken from within the time interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Kirchhoff.Weights.KernelSmooth

/-- Differentiate against a fixed square-integrable kernel. -/
theorem hasDerivWithinAt_pair {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → ℝ} (hg : MemLp g 2 ν) {J : Set ℝ} {t : ℝ}
    {u : ℝ → Lp ℝ 2 ν} {v : Lp ℝ 2 ν} (hu : HasDerivWithinAt u v J t) :
    HasDerivWithinAt (fun s => ∫ y, g y * u s y ∂ν) (∫ y, g y * v y ∂ν) J t := by
  have he (w : Lp ℝ 2 ν) : ⟪w, hg.toLp g⟫ = ∫ y, g y * w y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [Real.inner_apply, hy, mul_comm]
  have hc : HasDerivWithinAt (fun _ => hg.toLp g) 0 J t := hasDerivWithinAt_const _ _ _
  simpa only [inner_zero_right, zero_add, he] using hu.inner ℝ hc

end Kirchhoff.Weights.KernelSmooth

namespace Kirchhoff.Weights.Domains.Radial

variable {d : ℕ} {Ω : Set (Space d)}

theorem hasDerivWithinAt_average_time (θ : Profile) {r : ℝ} (hr : 0 < r) (x : Space d)
    {J : Set ℝ} {t : ℝ} {u : ℝ → H Ω} {v : H Ω} (hu : HasDerivWithinAt u v J t) :
    HasDerivWithinAt (fun s => average θ r x (u s)) (average θ r x v) J t := by
  have hs : HasCompactSupport (kernel θ r x) :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) (kernel_support θ hr x)
  exact KernelSmooth.hasDerivWithinAt_pair
    (((kernel_smooth θ r x).continuous.memLp_of_hasCompactSupport (μ := volume) hs).restrict Ω) hu

theorem hasDerivAt_average_time (θ : Profile) {r : ℝ} (hr : 0 < r) (x : Space d)
    {t : ℝ} {u : ℝ → H Ω} {v : H Ω} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => average θ r x (u s)) (average θ r x v) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_average_time θ hr x hu.hasDerivWithinAt)

end Kirchhoff.Weights.Domains.Radial
