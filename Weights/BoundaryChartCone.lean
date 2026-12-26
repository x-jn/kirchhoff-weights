module

public import Weights.ConeGeometry
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A local inward cone from a smooth defining function

The path starts at any nearby point in the domain. Compactness of the
unit time interval gives one ball of admissible velocities and one
neighbourhood of admissible starting points.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.BoundaryChart

open Set Filter Metric
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {x₀ v : Space d} {f : Space d → ℝ}

theorem line_deriv (x y : Space d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • y) y s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const y).const_add x

private theorem ray_mono (hf : ContDiff ℝ ∞ f) (x y : Space d)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ f (x + t • y) y) :
    StrictMonoOn (fun t : ℝ => f (x + t • y)) (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn ?_
  intro t ht
  have h : HasDerivAt (fun t : ℝ => f (x + t • y)) (fderiv ℝ f (x + t • y) y) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_deriv x y t)
  rw [h.deriv]
  exact hd t (interior_subset ht)

private theorem cone_tube (hf : ContDiff ℝ ∞ f) {R : ℝ} {w : Space d}
    (hw : ‖w‖ < R) (hp : ∀ x ∈ ball x₀ R, 0 < fderiv ℝ f x w) :
    ∀ᶠ z : Space d × Space d in 𝓝 (x₀,w), ∀ t ∈ Icc (0 : ℝ) 1,
      z.1 + t • z.2 ∈ ball x₀ R ∧ 0 < fderiv ℝ f (z.1 + t • z.2) z.2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  let q (z : (Space d × Space d) × ℝ) := z.1.1 + z.2 • z.1.2
  have hq : Continuous q := continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)
  have hb : q ((x₀,w),t) ∈ ball x₀ R := by
    change x₀ + t • w ∈ ball x₀ R
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw
  have hd : Continuous (fun z => fderiv ℝ f (q z) z.1.2) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp hq).clm_apply continuous_fst.snd
  have he : ∀ᶠ z in 𝓝 ((x₀,w),t), q z ∈ ball x₀ R :=
    (hq.tendsto ((x₀,w),t)).eventually (isOpen_ball.eventually_mem hb)
  have he' : ∀ᶠ z in 𝓝 ((x₀,w),t), 0 < fderiv ℝ f (q z) z.1.2 :=
    (hd.tendsto ((x₀,w),t)).eventually (Ioi_mem_nhds (hp _ hb))
  exact he.and he'

/-- A nonzero inward derivative at the centre suffices for a common
strictly inward cone in any prescribed spatial ball. -/
theorem cone_of_defining (hf : ContDiff ℝ ∞ f)
    (hΩ : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < f x)
    (hv : 0 < fderiv ℝ f x₀ v) {r : ℝ} (hr : 0 < r) :
    LocalCone x₀ Ω (Ω ∩ ball x₀ r) := by
  have hD := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hu : ∀ᶠ x in 𝓝 x₀, 0 < fderiv ℝ f x v :=
    (hD.clm_apply continuous_const).continuousAt.eventually (Ioi_mem_nhds hv)
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hΩ.and ((isOpen_ball.eventually_mem (mem_ball_self (x := x₀) hr)).and hu))
  let a := R / (‖v‖ + 1)
  have hv' : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have ha : 0 < a := div_pos hR hv'
  have hs : ‖a • v‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc
      _ < a * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ha
      _ = R := div_mul_cancel₀ _ hv'.ne'
  let w := a • v
  have ht := cone_tube (x₀ := x₀) hf (w := w) hs (fun x hx => by
    rw [show w = a • v from rfl, map_smul, smul_eq_mul]
    exact mul_pos ha (h x hx).2.2)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp ht
  refine ⟨w, ε, hε, ?_⟩
  intro x hx y hy t ht
  have H := hε' (x,y) (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hx.2) (mem_ball.mp hy))
  have hm := ray_mono hf x y (fun t ht => (H t ht).2)
  have h0 : x ∈ ball x₀ R := by simpa using (H 0 (left_mem_Icc.mpr zero_le_one)).1
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have h₁ : f x < f (x + t • y) := by
    simpa using hm (left_mem_Icc.mpr zero_le_one) ht' ht.1
  have hh := h _ (H _ ht').1
  exact ⟨hh.1.mpr (((h _ h0).1.mp hx.1).trans h₁), hh.2.1⟩

end Kirchhoff.Weights.Domains.BoundaryChart
