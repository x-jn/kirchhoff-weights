module

public import Weights.DomainPatchWeights
public import Weights.ChartRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform size, support and lower mass of the local averages
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a x y : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {ν : Measure (Space d)} {r : ℝ}

private theorem profile_bound (θ : Shape) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → |θ.f t| ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    θ.smooth.continuous.continuousOn
  refine ⟨|M|+1, by positivity, fun t ht => ?_⟩
  by_cases h : t ≤ 1
  · rw [← Real.norm_eq_abs]
    exact (hM t ⟨ht,h⟩).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  · rw [θ.vanish t (le_of_not_ge h), abs_zero]
    positivity

theorem q_nonneg (hx : x ∈ P.K) (hy : y ∈ P.K) : 0 ≤ R.q (x,y) :=
  (mul_nonneg P.low.le (sq_nonneg _)).trans (P.bounds x hx y hy).1

theorem kernel_bound (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) :
    ∃ B : ℝ, 0 < B ∧ ∀ r > 0, ∀ x y : Space d, |P.kernel A θ r x y| ≤ B * (r ^ d)⁻¹ := by
  obtain ⟨B,hB,hθ⟩ := profile_bound θ
  obtain ⟨C,hC⟩ := (P.compact_K.prod P.compact_K).exists_bound_of_continuousOn
    ((P.truncate_smooth ha).continuousOn.mono P.inside)
  refine ⟨(|C|+1)*B, by positivity, fun r hr x y => ?_⟩
  by_cases h : (x,y) ∈ P.K ×ˢ P.K
  · have hc : |P.truncate A (x,y)| ≤ |C|+1 := by
      rw [← Real.norm_eq_abs]
      exact (hC _ h).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    have ht := hθ (R.q (x,y) / r ^ 2) (div_nonneg (P.q_nonneg h.1 h.2) (sq_nonneg _))
    rw [kernel, core, abs_mul, abs_mul, abs_of_pos (show 0 < (r^d)⁻¹ by positivity),
      mul_comm ((r ^ d)⁻¹), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc ht (abs_nonneg _) (by positivity))
      (by positivity)
  · have hz : P.truncate A (x,y) = 0 := by
      by_cases hx : x ∈ P.K
      · exact P.truncate_zero A x y (fun hy => h ⟨hx,hy⟩)
      · simp [truncate, P.cut_zero hx]
    rw [kernel, hz, zero_mul, abs_zero]
    positivity

theorem kernel_narrow (A : Space d × Space d → ℝ) (θ : Shape)
    (hx : x ∈ P.U) (hr : 0 < r) (y : Space d)
    (hy : (Real.sqrt P.c)⁻¹ * r ≤ ‖y-x‖) :
    P.kernel A θ r x y = 0 := by
  by_cases hk : y ∈ P.K
  · have hc := Real.sqrt_pos.mpr P.low
    have hs : r ≤ Real.sqrt P.c * ‖y-x‖ := (inv_mul_le_iff₀ hc).mp hy
    have ht := pow_le_pow_left₀ hr.le hs 2
    rw [mul_pow, Real.sq_sqrt P.low.le] at ht
    have hq := ht.trans (P.bounds _ (P.U_subset hx) _ hk).1
    rw [kernel, core, θ.vanish _ ((one_le_div (sq_pos_of_pos hr)).mpr hq), mul_zero, mul_zero]
  · exact P.kernel_zero _ _ _ _ _ hk

theorem kernel_estimate (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape) (hx : x ∈ P.U) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (P.kernel A θ r x) ∧
        (∀ y, |P.kernel A θ r x y| ≤ B * (r^d)⁻¹) ∧
        ∀ y, C*r ≤ ‖y-x‖ → P.kernel A θ r x y = 0 := by
  obtain ⟨B,hB,h⟩ := P.kernel_bound ha θ
  refine ⟨_,B, inv_pos.mpr (Real.sqrt_pos.mpr P.low),hB,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨(P.test ha θ hr x).smooth.continuous, h r hr x, P.kernel_narrow A θ hx hr⟩

theorem kernel_nonneg (hA : ∀ z ∈ R.D, 0 ≤ A z) (hx : x ∈ P.U) (hr : 0 < r)
    (y : Space d) : 0 ≤ P.kernel A Domains.Radial.base r x y := by
  by_cases hy : y ∈ P.K
  · have hd : (x,y) ∈ R.D := P.inside ⟨P.U_subset hx,hy⟩
    have hb := Domains.Radial.base_nonneg _
      (div_nonneg (P.q_nonneg (P.U_subset hx) hy) (sq_nonneg r))
    exact mul_nonneg (mul_nonneg (mul_nonneg P.cut.nonneg P.cut.nonneg) (hA _ hd))
      (mul_nonneg (by positivity) hb)
  · rw [P.kernel_zero _ _ _ _ _ hy]

private theorem radial_small (hx : x ∈ P.K) (hy : y ∈ P.K) (hr : 0 < r)
    (h : ‖y-x‖ ≤ (Real.sqrt (2*P.C))⁻¹ * r) :
    Domains.Radial.base.f (R.q (x,y) / r ^ 2) = 1 := by
  have hc := P.high
  have he : P.C * ((Real.sqrt (2*P.C))⁻¹ * r) ^ 2 = r^2/2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hq := (P.bounds _ hx _ hy).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) hc.le)
  rw [he] at hq
  apply Domains.Radial.cutoff.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (P.q_nonneg hx hy) (sq_nonneg _))]
  change R.q (x,y) / r ^ 2 ≤ 1/2
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)

theorem kernel_lower (ha : ContDiffOn ℝ ∞ A R.D) (hx : x ∈ P.U) (hdiag : A (x,x) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y, ‖y-x‖ ≤ c*r →
      1/2 * (r^d)⁻¹ ≤ P.kernel A Domains.Radial.base r x y := by
  let c := (Real.sqrt (2*P.C))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) P.high))
  have hd : (x,x) ∈ R.D := P.inside ⟨P.U_subset hx,P.U_subset hx⟩
  have hcont : ContinuousAt (fun y => A (x,y)) x :=
    (ha.contDiffAt (R.open_D.mem_nhds hd)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hn : ∀ᶠ y in 𝓝 x, y ∈ P.U ∧ 1/2 < A (x,y) :=
    (P.open_U.eventually_mem hx).and (hcont.eventually
      (lt_mem_nhds (by linarith : 1/2 < A (x,x))))
  obtain ⟨ε,hε,hB⟩ := nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hc)] with r hr y hy
  have hm : y ∈ closedBall x ε := by
    rw [mem_closedBall, dist_eq_norm]
    exact hy.trans (by rw [mul_comm]; exact ((lt_div_iff₀ hc).mp hr.2).le)
  obtain ⟨hyU,hyA⟩ := hB hm
  rw [kernel, truncate, P.cut_one hx, P.cut_one hyU, one_mul, one_mul, core,
    P.radial_small (P.U_subset hx) (P.U_subset hyU) hr.1 hy, mul_one]
  exact mul_le_mul_of_nonneg_right hyA.le (inv_nonneg.mpr (pow_nonneg hr.1.le _))

end Kirchhoff.Weights.Domains.Chart.Patch
