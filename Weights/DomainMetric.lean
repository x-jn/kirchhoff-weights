module

public import Weights.DomainWaves
public import Weights.Eikonal
import Mathlib.Tactic.Ring

/-!
# Local real oscillatory tests for a smooth cometric

The two quadrature waves share the same amplitude and phase. Pairing
their squared residuals removes all oscillations pointwise.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Real
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {χ ψ f g : Space d → ℝ}

/-- Local expression of a scalar negative Laplacian with inverse metric
G and first-order coefficients b. -/
def expression (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (f : Space d → ℝ) (x : Space d) : ℝ :=
  -(∑ i, ∑ j, G x (dir j) i * partialD j (partialD i f) x)
    - ∑ i, b x i * partialD i f x

def phase (ψ : Space d → ℝ) (r θ : ℝ) (x : Space d) : ℝ := r * ψ x - θ

def wave (χ : Test V) (ψ : Space d → ℝ) (hs : ContDiff ℝ ∞ ψ)
    (r θ : ℝ) : Test V where
  f := χ.f * (fun x => cos (phase ψ r θ x))
  smooth := χ.smooth.mul ((contDiff_const.mul hs).sub contDiff_const).cos
  compact := χ.compact.mul_right
  inside := tsupport_mul_subset_left.trans χ.inside

private theorem smooth_partial (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialD i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    partialD i (f * g) = f * partialD i g + g * partialD i f := by
  funext x
  rw [partialD, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem mixed_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin d) (x : Space d) :
    partialD j (partialD i (f * g)) x =
      f x * partialD j (partialD i g) x + partialD i g x * partialD j f x +
      (g x * partialD j (partialD i f) x + partialD i f x * partialD j g x) := by
  rw [partial_mul hf hg]
  have h₁ := (hf.mul (smooth_partial hg i)).differentiable (by simp) x
  have h₂ := (hg.mul (smooth_partial hf i)).differentiable (by simp) x
  have he : partialD j (f * partialD i g + g * partialD i f) x =
      partialD j (f * partialD i g) x + partialD j (g * partialD i f) x :=
    congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j)) (fderiv_add h₁ h₂)
  rw [he, partial_mul hf (smooth_partial hg i), partial_mul hg (smooth_partial hf i)]
  rfl

private theorem phase_smooth (hψ : ContDiff ℝ ∞ ψ) (r θ : ℝ) :
    ContDiff ℝ ∞ (phase ψ r θ) := (contDiff_const.mul hψ).sub contDiff_const

private theorem phase_deriv (hψ : ContDiff ℝ ∞ ψ) (r θ : ℝ) (x : Space d) :
    HasFDerivAt (phase ψ r θ) (r • fderiv ℝ ψ x) x :=
  (((hψ.differentiable (by simp) x).hasFDerivAt).const_mul r).sub_const θ

private theorem partial_cos (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) (r θ : ℝ) :
    partialD i (fun y => cos (phase ψ r θ y)) =
      (fun y => -sin (phase ψ r θ y)) * (fun y => r * partialD i ψ y) := by
  funext x
  rw [partialD, (phase_deriv hψ r θ x).cos.fderiv]
  rfl

private theorem mixed_cos (hψ : ContDiff ℝ ∞ ψ) (i j : Fin d) (r θ : ℝ) (x : Space d) :
    partialD j (partialD i (fun y => cos (phase ψ r θ y))) x =
      -(r * partialD j (partialD i ψ) x) * sin (phase ψ r θ x)
      - r ^ 2 * partialD i ψ x * partialD j ψ x * cos (phase ψ r θ x) := by
  rw [partial_cos hψ]
  have h := (phase_deriv hψ r θ x).sin.neg
  have k := (((smooth_partial hψ i).differentiable (by simp) x).hasFDerivAt).const_mul r
  refine Eq.trans (congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j)) (h.mul k).fderiv) ?_
  change -sin (phase ψ r θ x) * (r * partialD j (partialD i ψ) x)
    + r * partialD i ψ x * -(cos (phase ψ r θ x) * (r * partialD j ψ x)) = _
  ring

def mixedTerm (χ ψ : Space d → ℝ) (i j : Fin d) (x : Space d) : ℝ :=
  χ x * partialD j (partialD i ψ) x +
    partialD i ψ x * partialD j χ x + partialD i χ x * partialD j ψ x

def transport (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (χ ψ : Space d → ℝ) (x : Space d) : ℝ :=
  (∑ i, ∑ j, G x (dir j) i * mixedTerm χ ψ i j x) +
    ∑ i, b x i * (χ x * partialD i ψ x)

theorem residual (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (χ : Test V) (hψ : ContDiff ℝ ∞ ψ)
    (he : ∀ x ∈ tsupport χ.f, ⟪G x (_root_.gradient ψ x), _root_.gradient ψ x⟫ = 1)
    (r θ : ℝ) (x : Space d) :
    expression G b (wave χ ψ hψ r θ).f x - r ^ 2 * (wave χ ψ hψ r θ).f x =
      expression G b χ.f x * cos (phase ψ r θ x) +
      transport G b χ.f ψ x * (r * sin (phase ψ r θ x)) := by
  have hij (i j : Fin d) :
      G x (dir j) i * partialD j (partialD i (wave χ ψ hψ r θ).f) x =
      G x (dir j) i * partialD j (partialD i χ.f) x * cos (phase ψ r θ x) -
      G x (dir j) i * mixedTerm χ.f ψ i j x * (r * sin (phase ψ r θ x)) -
      G x (dir j) i * partialD i ψ x * partialD j ψ x *
        (r ^ 2 * χ.f x * cos (phase ψ r θ x)) := by
    rw [wave, mixed_mul χ.smooth (phase_smooth hψ r θ).cos, mixed_cos hψ,
      partial_cos hψ, partial_cos hψ]
    simp only [mixedTerm, Pi.mul_apply]
    ring
  have hi (i : Fin d) :
      b x i * partialD i (wave χ ψ hψ r θ).f x =
      b x i * partialD i χ.f x * cos (phase ψ r θ x) -
      b x i * (χ.f x * partialD i ψ x) * (r * sin (phase ψ r θ x)) := by
    rw [wave, partial_mul χ.smooth (phase_smooth hψ r θ).cos, partial_cos hψ]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

  have hc : (∑ i, ∑ j, G x (dir j) i * partialD i ψ x * partialD j ψ x) *
      (r ^ 2 * χ.f x * cos (phase ψ r θ x)) = r ^ 2 * χ.f x * cos (phase ψ r θ x) := by
    by_cases hx : x ∈ tsupport χ.f
    · have h : (∑ i, ∑ j, G x (dir j) i * partialD i ψ x * partialD j ψ x) = 1 :=
        (Eikonal.coordinate_pairing (G x) ψ x).symm.trans (he x hx)
      rw [h, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  unfold expression transport
  simp_rw [hij, hi, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hc]
  simp only [wave, Pi.mul_apply]
  ring

end Kirchhoff.Weights.Domains.Chart
