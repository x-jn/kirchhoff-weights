module

public import Weights.BoundaryChartImplicit
public import Weights.BoundaryChartNormal

/-!
# Characterizing a smooth boundary by regular local defining functions

Every regular defining function has a nonvanishing coordinate derivative.
We solve along this direction and use strict monotonicity on a product
neighbourhood to recover the side of the domain, as well as the level set.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d} {n : Fin d}
  {f : Space d → ℝ} {σ : ℝ}

namespace BoundaryChart

private theorem direction (h : fderiv ℝ f x₀ ≠ 0) :
    ∃ n, partialD n f x₀ ≠ 0 := by
  by_contra! hz
  have he : _root_.gradient f x₀ = 0 := by
    ext i
    simpa only [gradient_component, PiLp.zero_apply] using hz i
  apply h
  rw [← toDual_gradient, he, map_zero]

private theorem increasing (hf : ContDiff ℝ ∞ f)
    (hp : 0 < σ * partialD n f x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball x₀ r,
      StrictMonoOn (fun t : ℝ => σ * f (x + t • dir n)) (ball 0 r) := by
  have hd : Continuous (partialD n f) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hc : Continuous (fun z : Space d × ℝ => σ * partialD n f (z.1 + z.2 • dir n)) :=
    continuous_const.mul (hd.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
  have h : ∀ᶠ z in 𝓝 (x₀,(0 : ℝ)), 0 < σ * partialD n f (z.1 + z.2 • dir n) :=
    (hc.tendsto (x₀,0)).eventually (Ioi_mem_nhds (by simpa using hp))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨r,hr,fun x hx => strictMonoOn_of_deriv_pos (convex_ball 0 r)
    (continuous_const.mul (hf.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).continuousOn ?_⟩
  intro t ht
  have h₁ : HasDerivAt (fun s : ℝ => f (x + s • dir n)) (partialD n f (x + t • dir n)) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_deriv x (dir n) t)
  rw [(h₁.const_mul σ).deriv]
  apply he (x,t)
  rw [mem_ball, Prod.dist_eq]
  exact max_lt (mem_ball.mp hx) (mem_ball.mp (interior_subset ht))

private theorem vertical_side (hσ : σ = 1 ∨ σ = -1) (x : Space d)
    {r u t : ℝ} (hm : StrictMonoOn (fun t : ℝ => σ * f (x + t • dir n)) (ball 0 r))
    (hu : u ∈ ball 0 r) (ht : t ∈ ball 0 r) (hz : f (x + u • dir n) = 0) :
    0 < f (x + t • dir n) ↔ 0 < σ * (t - u) := by
  rcases hσ with rfl | rfl
  · simpa [hz, sub_pos] using hm.lt_iff_lt hu ht
  · simpa [hz, sub_pos] using hm.lt_iff_lt ht hu

/-- On one open patch through a regular point the zero set and its
positive side are the graph and the indicated side of a smooth function. -/
theorem graph_of_defining (hf : ContDiff ℝ ∞ f) (h₀ : f x₀ = 0)
    (hd : fderiv ℝ f x₀ ≠ 0) :
    ∃ (n : Fin d) (σ : ℝ) (g : Space d → ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x ∧
        (0 < f x ↔ 0 < σ * (x n - g (horizontal x₀ n x))) := by
  obtain ⟨n,hn⟩ := direction hd
  obtain ⟨σ,hσ,hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * partialD n f x₀ := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  obtain ⟨r,hr,hm⟩ := increasing hf hpos
  obtain ⟨u,hu,hc,hroot⟩ := smooth_root hf h₀ hn
  have hπ : Tendsto (horizontal x₀ n) (𝓝 x₀) (𝓝 x₀) := by
    simpa only [horizontal_self] using (horizontal_smooth x₀ n).continuous.tendsto x₀
  have hu' : Tendsto u (𝓝 x₀) (𝓝 0) := by simpa only [hu] using hc.tendsto
  have ht : Tendsto (fun x : Space d => x n - x₀ n) (𝓝 x₀) (𝓝 0) := by
    have hc' : Continuous (fun x : Space d => x n - x₀ n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) n).continuous.sub continuous_const
    simpa using hc'.tendsto x₀
  refine ⟨n,σ,fun y => x₀ n + u y,hσ, ?_⟩
  filter_upwards [hroot, hπ.eventually hroot, hπ.eventually (ball_mem_nhds _ hr),
    (hu'.comp hπ).eventually (ball_mem_nhds _ hr), ht.eventually (ball_mem_nhds _ hr)]
    with x hx hπx hπr hur htr
  refine ⟨contDiffAt_const.add hx.1, ?_⟩
  have he : horizontal x₀ n x + (x n - x₀ n) • dir n = x := by
    rw [horizontal, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  have hs := vertical_side hσ (horizontal x₀ n x) (hm _ hπr) hur htr hπx.2
  rw [he, sub_sub] at hs
  exact hs

end BoundaryChart

open BoundaryChart

/-- The local graph definition is equivalent to the usual regular
defining function condition. The open charts may be arbitrarily small,
and their orientations need not agree. -/
theorem SmoothBoundary.iff_defining :
    SmoothBoundary Ω ↔
      ∀ x₀ ∈ frontier Ω, ∃ (W : Set (Space d)) (f : Space d → ℝ), IsOpen W ∧ x₀ ∈ W ∧
        ContDiffOn ℝ ∞ f W ∧ fderiv ℝ f x₀ ≠ 0 ∧ ∀ x ∈ W, x ∈ Ω ↔ 0 < f x := by
  constructor
  · intro hs x₀ hx
    obtain ⟨n,σ,g,hσ,hg,hv,hΩ⟩ := hs.graph hx
    obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp hΩ
    refine ⟨W,fun y => σ * (y n - g y),ho,hw,(height_smooth n σ hg).contDiffOn,
      ?_, fun x hx => hW hx⟩
    intro he
    have hh := inward hg hv hσ x₀
    rw [he] at hh
    exact lt_irrefl (0 : ℝ) hh
  · intro hs x₀ hx
    obtain ⟨W,f,ho,hw,hf,hd,hΩ⟩ := hs x₀ hx
    obtain ⟨φ,hφ⟩ := exists_local_test ho hf hw
    have h : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < φ.f x := by
      filter_upwards [ho.eventually_mem hw, hφ] with x hx he
      rw [he]
      exact hΩ x hx
    have hd' : fderiv ℝ φ.f x₀ ≠ 0 := by rw [hφ.fderiv_eq]; exact hd
    obtain ⟨n,σ,g,hσ,hg⟩ := graph_of_defining φ.smooth
      (level_zero hx φ.smooth.continuous h) hd'
    obtain ⟨U,hU,hu,hu₀⟩ := _root_.mem_nhds_iff.mp (h.and hg)
    refine ⟨n,σ,U,g,hσ,hu,hu₀, ?_, ?_⟩
    · exact fun x hx => (hU hx).2.1.contDiffWithinAt
    · exact fun x hx => (hU hx).1.trans (hU hx).2.2

end Kirchhoff.Weights.Domains
