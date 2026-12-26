module

public import Weights.TraceBoundaryBump
public import Weights.BoundaryChartNormal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A nonnegative test detecting the side of a smooth boundary

A small cylinder in graph coordinates carries a test with nonpositive
inward vertical derivative throughout Ω and strictly negative derivative
at the designated boundary point. This avoids any use of surface measure.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set Filter Metric Function BoundaryChart
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d}
  {g : Space d → ℝ} {n : Fin d} {σ r : ℝ}

private theorem small_box (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1)
    (hz : σ * (x₀ n - g x₀) = 0) {K : Set (Space d)} (hk : K ∈ 𝓝 x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Space d,
      dist (horizontal x₀ n x) x₀ ≤ r → |σ * (x n - g x)| ≤ r → x ∈ K := by
  let R := fun p : Space d × ℝ => p.1 + (σ * p.2 + g p.1 - x₀ n) • dir n
  have hr : Continuous R :=
    continuous_fst.add ((((continuous_const.mul continuous_snd).add
      (hg.continuous.comp continuous_fst)).sub continuous_const).smul continuous_const)
  have hrx (x : Space d) : R (horizontal x₀ n x,σ * (x n-g x)) = x := by
    change horizontal x₀ n x + (σ * (σ * (x n-g x)) +
      g (horizontal x₀ n x) - x₀ n) • dir n = x
    unfold horizontal
    rw [hv,add_assoc,← add_smul]
    have he : x₀ n - x n + (σ * (σ * (x n-g x)) + g x - x₀ n) = 0 := by
      rcases hσ with rfl|rfl <;> ring
    rw [he,zero_smul,add_zero]
  have hr₀ : R (x₀,0) = x₀ := by
    simpa only [horizontal_self,hz] using hrx x₀
  have ht : Tendsto R (𝓝 (x₀,0)) (𝓝 x₀) := by
    simpa only [hr₀] using hr.tendsto (x₀,0)
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht hk)
  refine ⟨r,hr',fun x hx hy => ?_⟩
  have hm : (horizontal x₀ n x,σ * (x n-g x)) ∈ closedBall (x₀,(0:ℝ)) r :=
    mem_closedBall.mpr (max_le hx (by simpa only [dist_zero_right,Real.norm_eq_abs] using hy))
  simpa only [mem_preimage,hrx] using hs hm

private def detector (x₀ : Space d) (n : Fin d) (g : Space d → ℝ)
    (σ r : ℝ) (b : ContDiffBump x₀) (x : Space d) : ℝ :=
  b (horizontal x₀ n x) * fall r (σ * (x n - g x))

private theorem detector_smooth (hg : ContDiff ℝ ∞ g) (n : Fin d) (σ r : ℝ)
    (b : ContDiffBump x₀) : ContDiff ℝ ∞ (detector x₀ n g σ r b) :=
  (b.contDiff.comp (horizontal_smooth x₀ n)).mul
    ((fall_smooth r).comp (height_smooth n σ hg))

private theorem detector_deriv (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1)
    (r : ℝ) (b : ContDiffBump x₀) (x : Space d) :
    σ * partialD n (detector x₀ n g σ r b) x =
      b (horizontal x₀ n x) * deriv (fall r) (σ * (x n - g x)) := by
  let H := fun x : Space d => σ * (x n - g x)
  have hh : HasDerivAt (fun t : ℝ => detector x₀ n g σ r b (x + t • dir n))
      (partialD n (detector x₀ n g σ r b) x) 0 :=
    ((detector_smooth hg n σ r b).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv x (dir n) 0) (by simp)
  have hH : HasDerivAt (fun t : ℝ => H (x + t • dir n)) σ 0 := by
    rw [← partialD_height hg hv σ x]
    exact ((height_smooth n σ hg).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv x (dir n) 0) (by simp)
  have hF := (((fall_smooth r).differentiable (by simp) (H x)).hasDerivAt.comp_of_eq
    0 hH (by simp)).const_mul (b (horizontal x₀ n x))
  simp only [detector,horizontal_shift] at hh
  rw [hh.unique hF]
  unfold H
  rcases hσ with rfl|rfl <;> ring

/-- A nonnegative probe in any prescribed neighbourhood of a boundary
point, whose signed vertical derivative has a strict sign there. -/
theorem graph_probe (hx : x₀ ∈ frontier Ω) (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1)
    (hΩ : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < σ * (x n - g x))
    {K : Set (Space d)} (hk : K ∈ 𝓝 x₀) :
    ∃ φ : Test (univ : Set (Space d)), tsupport φ.f ⊆ K ∧ (∀ x, 0 ≤ φ.f x) ∧
      (∀ x ∈ Ω, σ * partialD n φ.f x ≤ 0) ∧ σ * partialD n φ.f x₀ < 0 := by
  have hz := graph_zero hx hg hΩ
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hk hΩ)
  obtain ⟨r,hr,hbox⟩ := small_box hg hv hσ hz (closedBall_mem_nhds x₀ hR)
  let b : ContDiffBump x₀ := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ := detector x₀ n g σ r b
  have hs : tsupport ψ ⊆ closedBall x₀ R := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx'
    change b (horizontal x₀ n x) * fall r (σ * (x n - g x)) ≠ 0 at hx'
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx'
    apply hbox x
    · exact le_of_not_gt (fun h => h₁ (b.zero_of_le_dist h.le))
    · exact abs_le.mpr ⟨le_of_not_gt fun h => h₂ (fall_left hr h.le),
        le_of_not_gt fun h => h₂ (fall_right hr h.le)⟩
  have hcomp : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨⟨ψ,detector_smooth hg n σ r b,hcomp,subset_univ _⟩,
    hs.trans (hsub.trans inter_subset_left),fun _ => mul_nonneg b.nonneg (fall_nonneg hr _),?_,?_⟩
  · intro x hx'
    change σ * partialD n ψ x ≤ 0
    by_cases hm : x ∈ tsupport ψ
    · have hh : 0 < σ * (x n - g x) := (hsub (hs hm)).2.mp hx'
      rw [show ψ = detector x₀ n g σ r b from rfl,detector_deriv hg hv hσ]
      exact mul_nonpos_of_nonneg_of_nonpos b.nonneg (fall_deriv_nonpos hr hh)
    · have hzero : partialD n ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir n) h) hm)
      rw [hzero,mul_zero]
  · change σ * partialD n (detector x₀ n g σ r b) x₀ < 0
    rw [detector_deriv hg hv hσ,horizontal_self,hz,fall_deriv_zero hr,
      b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    norm_num

end Kirchhoff.Weights.Domains.TraceBoundary
