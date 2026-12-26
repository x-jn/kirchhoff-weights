module

public import Weights.DomainChartTests
public import Weights.DomainPatchWeights
public import Weights.DomainParametrix
public import Weights.DomainTransport
import Mathlib.Tactic.Ring

/-!
# A localized differential identity with no cutoff error
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a x y : Space d} {R : Radial G V a} (P : Patch R)
  {A F : Space d × Space d → ℝ} {b : Space d → Space d} {r : ℝ} {j : ℕ}

theorem kernel_far (A : Space d × Space d → ℝ) (θ : Shape) (hr : 0 < r)
    (hy : r ^ 2 ≤ R.q (x,y)) : P.kernel A θ r x y = 0 := by
  simp only [kernel, core, θ.vanish _ ((one_le_div (sq_pos_of_pos hr)).mpr hy), mul_zero]

theorem kernel_deriv_far (A : Space d × Space d → ℝ) (θ : Shape) (hr : 0 < r)
    (hy : r ^ 2 < R.q (x,y)) : P.kernelDerivative A θ r x y = 0 := by
  have hh : 1 < R.q (x,y) / r ^ 2 := (one_lt_div (sq_pos_of_pos hr)).mpr hy
  have he : θ.f =ᶠ[𝓝 (R.q (x,y) / r ^ 2)] 0 := by
    filter_upwards [Ioi_mem_nhds hh] with s hs
    exact θ.vanish _ (le_of_lt hs)
  simp [kernelDerivative, coreDerivative, core, corePrime, he.deriv_eq, he.eq_of_nhds]

theorem kernel_far_local (A : Space d × Space d → ℝ) (θ : Shape) (hr : 0 < r)
    (hr' : r ≤ P.radius) (hx : x ∈ P.U) (hy : y ∉ ball a P.cut.rIn) :
    P.kernel A θ r x =ᶠ[𝓝 y] 0 := by
  by_cases hk : y ∈ P.K
  · have hD : (x,y) ∈ R.D := P.inside ⟨P.U_subset hx,hk⟩
    have hq : ContinuousAt (fun w => R.q (x,w)) y :=
      (smoothAt_slice (R.smooth_q.contDiffAt (R.open_D.mem_nhds hD))).continuousAt
    have hg := (pow_le_pow_left₀ hr.le hr' 2).trans_lt (P.gap hx hk hy)
    filter_upwards [hq.eventually (Ioi_mem_nhds hg)] with w hw
    exact P.kernel_far A θ hr (le_of_lt hw)
  filter_upwards [P.compact_K.isClosed.isOpen_compl.mem_nhds hk] with w hw
  exact P.kernel_zero A θ _ _ _ hw

theorem kernel_near_local (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ)
    (hx : x ∈ P.U) (hy : y ∈ ball a P.cut.rIn) :
    P.kernel A θ r x =ᶠ[𝓝 y] (fun w => (A * scalar R.q θ r) (x,w)) := by
  filter_upwards [P.cut.eventuallyEq_one_of_mem_ball hy] with w hw
  change P.cut w = 1 at hw
  simp only [kernel, truncate, P.cut_one hx, hw, one_mul, Pi.mul_apply, scalar]

theorem kernel_equation (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (ha : ContDiffOn ℝ ∞ A R.D)
    (hsource : ∀ z ∈ R.D, R.source b j A z = F z)
    (θ : Shape) (hr : 0 < r) (hr' : r ≤ P.radius) (hx : x ∈ P.U) (y : Space d) :
    P.kernelDerivative A θ r x y + (2*(j : ℝ)/r) * P.kernel A θ r x y =
      P.kernel F θ r x y / r + (r/2) *
        (P.kernel (applyY G b A) θ.primitive r x y -
          expression G b (P.kernel A θ.primitive r x) y) := by
  by_cases hy : y ∈ ball a P.cut.rIn
  · have hk : y ∈ P.K := (closedBall_subset_closedBall P.cut.rIn_lt_rOut.le)
      (ball_subset_closedBall hy)
    have hD : (x,y) ∈ R.D := P.inside ⟨P.U_subset hx,hk⟩
    have he := scale_equation (ha.contDiffAt (R.open_D.mem_nhds hD))
      (R.smooth_q.contDiffAt (R.open_D.mem_nhds hD)) (hs y (P.K_subset hk))
      (R.eikonal _ hD) b θ hr j
    rw [expression_congr (P.kernel_near_local A θ.primitive r hx hy)]
    have hc : P.cut y = 1 := P.cut.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [kernelDerivative, kernel, truncate, P.cut_one hx, hc, one_mul, ← hsource _ hD]
    exact he
  · have hd : P.kernelDerivative A θ r x y = 0 := by
      by_cases hk : y ∈ P.K
      · exact P.kernel_deriv_far A θ hr
          ((pow_le_pow_left₀ hr.le hr' 2).trans_lt (P.gap hx hk hy))
      rw [kernelDerivative, P.truncate_zero _ _ _ hk, zero_mul]
    rw [hd, (P.kernel_far_local A θ hr hr' hx hy).eq_of_nhds,
      (P.kernel_far_local F θ hr hr' hx hy).eq_of_nhds,
      (P.kernel_far_local (applyY G b A) θ.primitive hr hr' hx hy).eq_of_nhds,
      expression_zero_of_eventually (P.kernel_far_local A θ.primitive hr hr' hx hy)]
    simp

end Kirchhoff.Weights.Domains.Chart.Patch
