module

public import Weights.BoundaryChartGraph
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Signed height and unit normal in a smooth boundary chart

The defining function is positive inside the domain. Its normalized
gradient thus points inward. A zero normal derivative is independent of
the choice of orientation.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryChart

open Set Filter
open scoped Topology ContDiff

variable {d : ℕ} {f g : Space d → ℝ} {Ω : Set (Space d)} {x₀ : Space d}
  {σ : ℝ} {n : Fin d}

theorem level_zero (hx : x₀ ∈ frontier Ω) (hf : Continuous f)
    (hΩ : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < f x) : f x₀ = 0 := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hΩ, (hf.tendsto x₀).eventually (Ioi_mem_nhds h)] with x he hy
    exact he.mpr hy
  · apply le_of_not_gt
    intro h
    apply mem_closure_iff_frequently.mp hx.1
    filter_upwards [hΩ, (hf.tendsto x₀).eventually (Iio_mem_nhds h)] with x he hy
    exact fun hmem => (he.mp hmem).not_gt hy

theorem height_smooth (n : Fin d) (σ : ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y : Space d => σ * (y n - g y)) :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) n).contDiff.sub hg)

theorem graph_zero (hx : x₀ ∈ frontier Ω) (hg : ContDiff ℝ ∞ g)
    (hΩ : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < σ * (x n - g x)) :
    σ * (x₀ n - g x₀) = 0 :=
  level_zero hx (height_smooth n σ hg).continuous hΩ

/-- In the local graph representation the entire zero set is boundary. -/
theorem graph_frontier_iff (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1)
    (hΩ : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < σ * (x n - g x)) :
    x₀ ∈ frontier Ω ↔ σ * (x₀ n - g x₀) = 0 := by
  refine ⟨fun hx => graph_zero hx hg hΩ, fun he => ?_⟩
  have hline : Tendsto (fun t : ℝ => x₀ + t • (σ • dir n)) (𝓝[>] 0) (𝓝 x₀) := by
    simpa using (line_deriv x₀ (σ • dir n) 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨mem_closure_of_tendsto hline ?_, fun hi =>
    (hΩ.self_of_nhds.mp (interior_subset hi)).ne he.symm⟩
  filter_upwards [hline.eventually hΩ, self_mem_nhdsWithin] with t ht ht0
  apply ht.mpr
  change 0 < t at ht0
  rw [smul_smul, hv]
  have hsub : x₀ n = g x₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by rcases hσ with rfl | rfl <;> simp))
  rcases hσ with rfl | rfl <;> simp [dir, hsub, ht0]

theorem partialD_height (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (σ : ℝ) (x : Space d) :
    partialD n (fun y : Space d => σ * (y n - g y)) x = σ := by
  have h := (((EuclideanSpace.proj (𝕜 := ℝ) n).hasFDerivAt (x := x)).sub
    (hg.differentiable (by simp) x).hasFDerivAt).const_mul σ
  have hh : partialD n (fun y : Space d => σ * (y n - g y)) x =
      σ * (dir n n - partialD n g x) :=
    congrArg (fun D : Space d →L[ℝ] ℝ => D (dir n)) h.fderiv
  rw [hh, vertical_deriv hg hv]
  simp [dir]

theorem gradient_component (f : Space d → ℝ) (x : Space d) (i : Fin d) :
    _root_.gradient f x i = partialD i f x := by
  rw [partialD, ← inner_gradient_left, dir, EuclideanSpace.inner_single_right]
  simp

theorem gradient_ne_zero (h : partialD n f x₀ ≠ 0) : _root_.gradient f x₀ ≠ 0 := by
  intro he
  apply h
  rw [← gradient_component, he]
  rfl

theorem height_gradient_ne_zero (hg : ContDiff ℝ ∞ g)
    (hv : ∀ x (t : ℝ), g (x + t • dir n) = g x) (hσ : σ = 1 ∨ σ = -1) (x : Space d) :
    _root_.gradient (fun y : Space d => σ * (y n - g y)) x ≠ 0 := by
  apply gradient_ne_zero (n := n)
  rw [partialD_height hg hv]
  rcases hσ with rfl | rfl <;> simp

/-- Unit inward normal where f is a regular defining function positive inside. -/
def inwardNormal (f : Space d → ℝ) (x : Space d) : Space d :=
  ‖_root_.gradient f x‖⁻¹ • _root_.gradient f x

theorem inwardNormal_norm (h : _root_.gradient f x₀ ≠ 0) : ‖inwardNormal f x₀‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) h

theorem inwardNormal_apply (f : Space d → ℝ) (x : Space d) (i : Fin d) :
    inwardNormal f x i = ‖_root_.gradient f x‖⁻¹ * partialD i f x := by
  rw [inwardNormal, PiLp.smul_apply, smul_eq_mul, gradient_component]

theorem sum_normal_eq_zero_iff (h : _root_.gradient f x₀ ≠ 0) (u : Fin d → ℝ) :
    (∑ i, u i * inwardNormal f x₀ i) = 0 ↔ (∑ i, u i * partialD i f x₀) = 0 := by
  have he : (∑ i, u i * inwardNormal f x₀ i) =
      ‖_root_.gradient f x₀‖⁻¹ * ∑ i, u i * partialD i f x₀ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inwardNormal_apply, mul_left_comm]
  rw [he, mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr h))]

end Kirchhoff.Weights.Domains.BoundaryChart
