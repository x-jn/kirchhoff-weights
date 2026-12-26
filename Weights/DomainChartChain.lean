module

public import Weights.DomainProfile
public import Weights.DomainMetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating a radial kernel in a variable metric

All differentiations are local at the second argument of the phase.
The profile is evaluated at the squared distance divided by the scale squared.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter Function
open scoped Topology ContDiff

variable {d : ℕ} {f g : Space d → ℝ} {x : Space d}

theorem partial_mul_at (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (i : Fin d) : partialD i (f * g) x = f x * partialD i g x + g x * partialD i f x := by
  rw [partialD, fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

private theorem partial_smooth_at (hf : ContDiffAt ℝ ∞ f x) (i : Fin d) :
    ContDiffAt ℝ ∞ (partialD i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem mixed_mul_at (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (i j : Fin d) :
    partialD j (partialD i (f * g)) x =
      f x * partialD j (partialD i g) x + partialD i g x * partialD j f x +
      (g x * partialD j (partialD i f) x + partialD i f x * partialD j g x) := by
  have h : partialD i (f*g) =ᶠ[𝓝 x] f * partialD i g + g * partialD i f := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with y hy hz
    rw [partialD, fderiv_mul (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
    rfl
  have h₁ : DifferentiableAt ℝ (f * partialD i g) x := (hf.mul (partial_smooth_at hg i)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (g * partialD i f) x := (hg.mul (partial_smooth_at hf i)).differentiableAt (by simp)
  have he : partialD j (partialD i (f*g)) x =
      partialD j (f * partialD i g) x + partialD j (g * partialD i f) x := by
    rw [partialD, h.fderiv_eq, fderiv_add h₁ h₂]
    rfl
  rw [he, partial_mul_at hf (partial_smooth_at hg i), partial_mul_at hg (partial_smooth_at hf i)]

abbrev Shape := Domains.Radial.Profile

def core (q : Space d → ℝ) (θ : Shape) (r : ℝ) (y : Space d) : ℝ :=
  (r ^ d)⁻¹ * θ.f (q y / r ^ 2)

def corePrime (q : Space d → ℝ) (θ : Shape) (r : ℝ) (y : Space d) : ℝ :=
  (r ^ d)⁻¹ * deriv θ.f (q y / r ^ 2)

theorem core_smooth_at (hf : ContDiffAt ℝ ∞ f x) (θ : Shape) (r : ℝ) :
    ContDiffAt ℝ ∞ (core f θ r) x :=
  contDiffAt_const.mul (θ.smooth.contDiffAt.comp x (hf.div_const _))

theorem partial_core (hf : DifferentiableAt ℝ f x) (θ : Shape) (r : ℝ) (i : Fin d) :
    partialD i (core f θ r) x = (r ^ 2)⁻¹ * corePrime f θ r x * partialD i f x := by
  have hd := hf.hasFDerivAt.mul_const (r ^ 2)⁻¹
  have hh := (θ.smooth.differentiable (by simp) (f x * (r ^ 2)⁻¹)).hasDerivAt
  have hc := (hh.comp_hasFDerivAt x hd).const_mul ((r ^ d)⁻¹)
  unfold partialD core corePrime
  simp only [div_eq_mul_inv]
  refine Eq.trans (congrArg (fun L : Space d →L[ℝ] ℝ => L (dir i)) hc.fderiv) ?_
  change (r ^ d)⁻¹ * (deriv θ.f (f x * (r ^ 2)⁻¹) *
    ((r ^ 2)⁻¹ * fderiv ℝ f x (dir i))) = _
  ring

theorem partial_primitive (hf : DifferentiableAt ℝ f x) (θ : Shape) (r : ℝ) (i : Fin d) :
    partialD i (core f θ.primitive r) x = -(r ^ 2)⁻¹ * (core f θ r x * partialD i f x) := by
  rw [partial_core hf, corePrime, (θ.hasDerivAt_primitive _).deriv, core]
  ring

theorem mixed_primitive (hf : ContDiffAt ℝ ∞ f x) (θ : Shape) (r : ℝ) (i j : Fin d) :
    partialD j (partialD i (core f θ.primitive r)) x =
      -(r ^ 2)⁻¹ * (core f θ r x * partialD j (partialD i f) x) -
      (r ^ 2)⁻¹ ^ 2 * corePrime f θ r x * partialD i f x * partialD j f x := by
  have he : partialD i (core f θ.primitive r) =ᶠ[𝓝 x]
      (fun y => -(r ^ 2)⁻¹ * (core f θ r * partialD i f) y) := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with y hy
    exact partial_primitive (hy.differentiableAt (by simp)) θ r i
  have hg := core_smooth_at hf θ r
  have hi := partial_smooth_at hf i
  have hd : DifferentiableAt ℝ (core f θ r * partialD i f) x :=
    (hg.mul hi).differentiableAt (by simp)
  rw [partialD, he.fderiv_eq, fderiv_const_mul hd]
  change -(r ^ 2)⁻¹ * partialD j (core f θ r * partialD i f) x = _
  rw [partial_mul_at hg hi, partial_core (hf.differentiableAt (by simp))]
  ring

def coreDerivative (q : Space d → ℝ) (θ : Shape) (r : ℝ) (y : Space d) : ℝ :=
  - (r⁻¹ * (d * core q θ r y + 2 * q y * (r ^ 2)⁻¹ * corePrime q θ r y))

private theorem power_derivative {r : ℝ} (hr : 0 < r) (d : ℕ) :
    HasDerivAt (fun s : ℝ => (s ^ d)⁻¹) (-(r ^ d)⁻¹ / r * d) r := by
  convert ((hasDerivAt_id' r).pow d).inv (pow_ne_zero d hr.ne') using 1
  cases d with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply, Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp

theorem hasDerivAt_core (q : Space d → ℝ) (θ : Shape) {r : ℝ} (hr : 0 < r)
    (y : Space d) :
    HasDerivAt (fun s => core q θ s y) (coreDerivative q θ r y) r := by
  have hg : HasDerivAt (fun s : ℝ => q y / s ^ 2)
      (-(2 / r ^ 2) * q y / r) r := by
    convert (hasDerivAt_const r (q y)).div ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr.ne') using 1
    norm_num
    field_simp
  have hf := (θ.smooth.differentiable (by simp) (q y / r ^ 2)).hasDerivAt
  convert (power_derivative hr d).mul (hf.comp r hg) using 1
  · rfl
  simp only [coreDerivative, core, corePrime, comp_apply]
  ring

end Kirchhoff.Weights.Domains.Chart
