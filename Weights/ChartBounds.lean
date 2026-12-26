module

public import Weights.ChartBoundsMetric
public import Weights.ChartBoundsLog

@[expose] public section

/-!
# Local quadratic comparison in radial coordinates

Both estimates hold with common constants on the same closed ball.
The lower radial estimate uses the exponential, and the upper estimate
uses the logarithm. No symmetry between the two base points is needed.
-/

noncomputable section

open Set Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace Kirchhoff.Weights.Domains.Chart.Radial

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d} {V : Set (Space d)}
  {a : Space d} (R : Radial G V a)

theorem local_bounds (hg : ContDiffOn ℝ ∞ G V)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      (closedBall a ε ×ˢ closedBall a ε ⊆ R.D) ∧
      (∀ x ∈ closedBall a ε, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪G x u,u⟫ ∧
        ⟪G x u,u⟫ ≤ C * ‖u‖ ^ 2) ∧
      ∀ x ∈ closedBall a ε, ∀ y ∈ closedBall a ε,
        c * ‖y-x‖ ^ 2 ≤ R.q (x,y) ∧ R.q (x,y) ≤ C * ‖y-x‖ ^ 2 := by
  obtain ⟨r,c,C,hr,hc,hC,_,hG⟩ := metric_bounds (a := a) hg hp (R.base_mem_nhds R.mem_D)
  obtain ⟨s,K,L,hs,hK,hL,hD,hl⟩ := R.log_bounds
  have hK' := zero_lt_one.trans_le hK
  have hL' := zero_lt_one.trans_le hL
  have hr' : closedBall a (min r s) ⊆ closedBall a r := closedBall_subset_closedBall (min_le_left ..)
  have hs' : closedBall a (min r s) ⊆ closedBall a s := closedBall_subset_closedBall (min_le_right ..)
  have hlow : c/K^2 ≤ c := div_le_self hc.le (one_le_pow₀ hK)
  have hhigh : C ≤ C*L^2 := le_mul_of_one_le_right hC.le (one_le_pow₀ hL)
  refine ⟨min r s,c/K^2,C*L^2,lt_min hr hs,by positivity,by positivity,
    fun _ h => hD ⟨hs' h.1,hs' h.2⟩,?_,?_⟩
  · intro x hx u
    obtain ⟨h₁,h₂⟩ := hG x (hr' hx) u
    exact ⟨(mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_right hhigh (sq_nonneg _))⟩
  · intro x hx y hy
    have hb := hl x (hs' hx) y (hs' hy) x (hs' hx)
    rw [R.log_diag x (hD ⟨hs' hx,hs' hx⟩), sub_zero] at hb
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hb.1 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hb.2 2
    rw [mul_pow] at h₁ h₂
    obtain ⟨hg₁,hg₂⟩ := hG x (hr' hx) (R.log (x,y))
    constructor
    · calc
        _ ≤ c/K^2 * (K^2 * ‖R.log (x,y)‖^2) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = c * ‖R.log (x,y)‖^2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hK').ne']
        _ ≤ _ := hg₁
    · calc
        _ ≤ C * ‖R.log (x,y)‖^2 := hg₂
        _ ≤ C * (L^2 * ‖y-x‖^2) := mul_le_mul_of_nonneg_left h₂ hC.le
        _ = _ := (mul_assoc ..).symm

end Kirchhoff.Weights.Domains.Chart.Radial
