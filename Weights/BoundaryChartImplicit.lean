module

public import Weights.BoundaryChartGraph
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Solving a regular level set in a coordinate direction

The implicit function theorem at the centre gives a smooth germ. Applying
uniqueness at neighbouring points puts every derivative order on the same
open patch.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryChart

open Set Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {n : Fin d} {f : Space d → ℝ} {x₀ : Space d}

private def vertical (n : Fin d) (f : Space d → ℝ) (z : Space d × ℝ) : ℝ :=
  f (z.1 + z.2 • dir n)

private theorem vertical_smooth (hf : ContDiff ℝ ∞ f) (n : Fin d) :
    ContDiff ℝ ∞ (vertical n f) :=
  hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

private theorem vertical_invertible (hf : ContDiff ℝ ∞ f) (n : Fin d) (x : Space d) (t : ℝ)
    (h : partialD n f (x + t • dir n) ≠ 0) :
    ((fderiv ℝ (vertical n f) (x,t)).comp (ContinuousLinearMap.inr ℝ (Space d) ℝ)).IsInvertible := by
  have h₁ := ((vertical_smooth hf n).differentiable (by simp) (x,t)).hasFDerivAt.comp
    t (hasFDerivAt_prodMk_right x t)
  have h₂ : HasDerivAt (fun s : ℝ => f (x + s • dir n)) (partialD n f (x + t • dir n)) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_deriv x (dir n) t)
  rw [h₁.unique (h₂.hasFDerivAt_equiv h)]
  exact ContinuousLinearMap.isInvertible_equiv

theorem smooth_root (hf : ContDiff ℝ ∞ f) (h₀ : f x₀ = 0)
    (hn : partialD n f x₀ ≠ 0) :
    ∃ u : Space d → ℝ, u x₀ = 0 ∧ ContinuousAt u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ u x ∧ f (x + u x • dir n) = 0 := by
  have h : ContDiffAt ℝ ∞ (vertical n f) (x₀,0) := (vertical_smooth hf n).contDiffAt
  have hi := vertical_invertible hf n x₀ 0 (by simpa using hn)
  have h1 : (∞ : ℕ∞ω) ≠ 0 := by simp
  let u := h.implicitFunction h1 hi
  have hu : u x₀ = 0 := h.implicitFunction_apply_self h1 hi
  have hd : ContDiffAt ℝ ∞ u x₀ := h.contDiffAt_implicitFunction h1 hi
  have hz : ∀ᶠ x in 𝓝 x₀, vertical n f (x,u x) = 0 := by
    have he : vertical n f (x₀,0) = 0 := by simp [vertical, h₀]
    exact (h.eventually_apply_implicitFunction h1 hi).mono fun _ hx => hx.trans he
  have hc : ∀ᶠ x in 𝓝 x₀, ContinuousAt u x :=
    ((hd.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hx => hx.continuousAt
  have hp : Continuous (partialD n f) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hp' : ContinuousAt (fun y => partialD n f (y + u y • dir n)) x₀ :=
    hp.continuousAt.comp (continuousAt_id.add (hd.continuousAt.smul continuousAt_const))
  have hne : ∀ᶠ x in 𝓝 x₀, partialD n f (x + u x • dir n) ≠ 0 :=
    hp'.eventually_ne (by simpa [hu] using hn)
  refine ⟨u,hu,hd.continuousAt, ?_⟩
  filter_upwards [hc, hz.eventually_nhds, hne] with x hcx hx hnx
  have hix := vertical_invertible hf n x (u x) hnx
  have hdx : ContDiffAt ℝ ∞ (vertical n f) (x,u x) := (vertical_smooth hf n).contDiffAt
  have ht : Tendsto (fun y => (y,u y)) (𝓝 x) (𝓝 (x,u x)) :=
    (continuousAt_id.prodMk hcx).tendsto
  have he : u =ᶠ[𝓝 x] hdx.implicitFunction h1 hix := by
    filter_upwards [hx, ht.eventually (hdx.eventually_apply_eq_iff_implicitFunction h1 hix)]
      with y hy hy'
    exact (hy'.mp (hy.trans hx.self_of_nhds.symm)).symm
  exact ⟨(hdx.contDiffAt_implicitFunction h1 hix).congr_of_eventuallyEq he, hx.self_of_nhds⟩

end Kirchhoff.Weights.Domains.BoundaryChart
