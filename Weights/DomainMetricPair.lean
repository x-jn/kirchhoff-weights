module

public import Weights.DomainMetric
import Mathlib.Tactic.Ring

/-!
# Paired local tests for the spectral density criterion
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Real
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {ν : Measure (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {U L : Test V → Lp ℝ 2 ν} {ψ : Space d → ℝ}

private theorem norm_sq (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem norm_sq_pair (f g : Lp ℝ 2 ν) :
    ‖f‖ ^ 2 + ‖g‖ ^ 2 = ∫ x, f x ^ 2 + g x ^ 2 ∂ν := by
  rw [norm_sq, norm_sq, integral_add (Lp.memLp f).integrable_sq (Lp.memLp g).integrable_sq]

theorem mass (hu : ∀ φ, (U φ : Space d → ℝ) =ᵐ[ν] φ.f) (χ : Test V)
    (hs : ContDiff ℝ ∞ ψ) (r : ℝ) :
    ‖U (wave χ ψ hs r 0)‖ ^ 2 + ‖U (wave χ ψ hs r (π/2))‖ ^ 2 = ‖U χ‖ ^ 2 := by
  rw [norm_sq_pair, norm_sq]
  apply integral_congr_ae
  filter_upwards [hu (wave χ ψ hs r 0), hu (wave χ ψ hs r (π/2)), hu χ] with x h₁ h₂ hχ
  rw [h₁, h₂, hχ]
  simp only [wave, Pi.mul_apply, phase, sub_zero, cos_sub_pi_div_two, mul_pow]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]

def defect (U L : Test V → Lp ℝ 2 ν) (φ : Test V) (r : ℝ) : Lp ℝ 2 ν :=
  L φ - r ^ 2 • U φ

private theorem defect_ae (hu : ∀ φ, (U φ : Space d → ℝ) =ᵐ[ν] φ.f)
    (hl : ∀ φ, (L φ : Space d → ℝ) =ᵐ[ν] expression G b φ.f) (φ : Test V) (r : ℝ) :
    (defect U L φ r : Space d → ℝ) =ᵐ[ν] (fun x => expression G b φ.f x - r ^ 2 * φ.f x) := by
  filter_upwards [Lp.coeFn_sub (L φ) (r ^ 2 • U φ), Lp.coeFn_smul (r ^ 2) (U φ),
    hl φ, hu φ] with x hsub hsm hL hφ
  rw [defect, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hL, hφ]
  rfl

private theorem defect_pair_ae (hu : ∀ φ, (U φ : Space d → ℝ) =ᵐ[ν] φ.f)
    (hl : ∀ φ, (L φ : Space d → ℝ) =ᵐ[ν] expression G b φ.f) (χ : Test V)
    (hs : ContDiff ℝ ∞ ψ)
    (he : ∀ x ∈ tsupport χ.f, ⟪G x (_root_.gradient ψ x), _root_.gradient ψ x⟫ = 1)
    (r : ℝ) :
    ∀ᵐ x ∂ν, defect U L (wave χ ψ hs r 0) r x ^ 2 +
        defect U L (wave χ ψ hs r (π/2)) r x ^ 2 =
      expression G b χ.f x ^ 2 + (r * transport G b χ.f ψ x) ^ 2 := by
  filter_upwards [defect_ae hu hl (wave χ ψ hs r 0) r,
    defect_ae hu hl (wave χ ψ hs r (π/2)) r] with x h₁ h₂
  rw [h₁, h₂, residual G b χ hs he, residual G b χ hs he]
  simp only [phase, sub_zero, cos_sub_pi_div_two, sin_sub_pi_div_two]
  have rot (a b t : ℝ) : (a * cos t + b * (r * sin t)) ^ 2 +
      (a * sin t + b * (r * -cos t)) ^ 2 = a ^ 2 + (r * b) ^ 2 := by
    calc
      _ = (a ^ 2 + (r * b) ^ 2) * (cos t ^ 2 + sin t ^ 2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  exact rot _ _ _

theorem defect_bound (hu : ∀ φ, (U φ : Space d → ℝ) =ᵐ[ν] φ.f)
    (hl : ∀ φ, (L φ : Space d → ℝ) =ᵐ[ν] expression G b φ.f) (χ : Test V)
    (hs : ContDiff ℝ ∞ ψ)
    (he : ∀ x ∈ tsupport χ.f, ⟪G x (_root_.gradient ψ x), _root_.gradient ψ x⟫ = 1)
    {r : ℝ} (hr : 1 ≤ r) :
    ‖defect U L (wave χ ψ hs r 0) r‖ ^ 2 + ‖defect U L (wave χ ψ hs r (π/2)) r‖ ^ 2 ≤
      r ^ 2 * (‖defect U L (wave χ ψ hs 1 0) 1‖ ^ 2 +
        ‖defect U L (wave χ ψ hs 1 (π/2)) 1‖ ^ 2) := by
  rw [norm_sq_pair, norm_sq_pair, ← integral_const_mul]
  have hi (f g : Lp ℝ 2 ν) : Integrable (fun x => f x ^ 2 + g x ^ 2) ν :=
    (Lp.memLp f).integrable_sq.add (Lp.memLp g).integrable_sq
  apply integral_mono_ae (hi _ _) ((hi _ _).const_mul _)
  filter_upwards [defect_pair_ae hu hl χ hs he r, defect_pair_ae hu hl χ hs he 1]
    with x h₁ h₂
  rw [h₁, h₂, one_mul, mul_pow, mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr)) le_rfl

theorem test_pos (ho : IsOpen V)
    (hν : ∀ W : Set (Space d), IsOpen W → W.Nonempty → W ⊆ V → 0 < ν W)
    (hu : ∀ φ, (U φ : Space d → ℝ) =ᵐ[ν] φ.f)
    (χ : Test V) (hx : ∃ x ∈ V, χ.f x = 1) :
    0 < ‖U χ‖ ^ 2 := by
  obtain ⟨x, hx, hχ⟩ := hx
  let W := V ∩ χ.f ⁻¹' ({0}ᶜ : Set ℝ)
  have hp : 0 < ν W := hν W (ho.inter (isClosed_singleton.isOpen_compl.preimage
    χ.smooth.continuous)) ⟨x, hx, show χ.f x ≠ 0 by rw [hχ]; exact one_ne_zero⟩ inter_subset_left
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have he := (hu χ).symm
  rw [hz] at he
  have he0 := he.trans (Lp.coeFn_zero ℝ 2 ν)
  have hzero : ν W = 0 := by
    apply measure_mono_null _ (ae_iff.mp he0)
    exact fun y hy => hy.2
  exact hp.ne' hzero

end Kirchhoff.Weights.Domains.Chart
