module

public import Weights.DomainSpectrum
public import Weights.DomainTests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequency coverage by interior plane waves

The calculus of the two cutoff waves and their real L² identities are adapted
from Kirchhoff/Domains/Quasimode/PlaneWave.lean and Residual.lean by
Jianuo Xu, x-jn/kirchhoff-blowup, revision
78f1f4e147152ae08450b23452da69b071dfae82, CC BY 4.0.
https://github.com/x-jn/kirchhoff-blowup/tree/78f1f4e147152ae08450b23452da69b071dfae82
We apply the bounded-inverse argument to an arbitrary self-adjoint extension
of the Laplacian on tests. In particular continuous spectrum is allowed.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Quasimode

open scoped ContDiff

variable {d : ℕ}

def phase (i : Fin d) (r θ : ℝ) (x : Space d) : ℝ := r * x i - θ

theorem phase_smooth (i : Fin d) (r θ : ℝ) : ContDiff ℝ ∞ (phase i r θ) :=
  (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const

private theorem phase_deriv (i : Fin d) (r θ : ℝ) (x : Space d) :
    HasFDerivAt (phase i r θ) (r • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul r).sub_const θ

private theorem partial_smooth {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (partialD j f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private theorem derivative_product {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : Fin d) :
    partialD j (f * g) = f * partialD j g + g * partialD j f := by
  funext x
  rw [partialD, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem derivative2_product {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : Fin d) (x : Space d) :
    partialD j (partialD j (f * g)) x = partialD j (partialD j f) x * g x +
      (2 * partialD j f x * partialD j g x + f x * partialD j (partialD j g) x) := by
  rw [derivative_product hf hg]
  have ha := (hf.mul (partial_smooth hg j)).differentiable (by simp) x
  have hb := (hg.mul (partial_smooth hf j)).differentiable (by simp) x
  have hs : partialD j (f * partialD j g + g * partialD j f) x =
      partialD j (f * partialD j g) x + partialD j (g * partialD j f) x := by
    exact congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j)) (fderiv_add ha hb)
  rw [hs, derivative_product hf (partial_smooth hg j),
    derivative_product hg (partial_smooth hf j)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem derivative_cos (i j : Fin d) (r θ : ℝ) :
    partialD j (fun x => Real.cos (phase i r θ x)) =
      fun x => -Real.sin (phase i r θ x) * (r * dir j i) := by
  funext x
  rw [partialD, (phase_deriv i r θ x).cos.fderiv]
  rfl

private theorem derivative2_cos (i j : Fin d) (r θ : ℝ) (x : Space d) :
    partialD j (partialD j (fun y => Real.cos (phase i r θ y))) x =
      -Real.cos (phase i r θ x) * (r * dir j i) ^ 2 := by
  rw [derivative_cos]
  refine Eq.trans (congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j))
    ((phase_deriv i r θ x).sin.neg.mul_const (r * dir j i)).fderiv) ?_
  change r * dir j i * -(Real.cos (phase i r θ x) * (r * dir j i)) = _
  ring

/-- The product rule cancels the term quadratic in the target frequency. -/
theorem residual {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin d) (r θ : ℝ)
    (x : Space d) :
    negLap (χ * (fun y => Real.cos (phase i r θ y))) x -
      r ^ 2 * (χ x * Real.cos (phase i r θ x)) =
    negLap χ x * Real.cos (phase i r θ x) +
      2 * r * partialD i χ x * Real.sin (phase i r θ x) := by
  have hterm (j : Fin d) :
      partialD j (partialD j (χ * (fun y => Real.cos (phase i r θ y)))) x =
        partialD j (partialD j χ) x * Real.cos (phase i r θ x) -
          (if j = i then 2 * r * partialD i χ x * Real.sin (phase i r θ x) +
            r ^ 2 * χ x * Real.cos (phase i r θ x) else 0) := by
    rw [derivative2_product hχ (phase_smooth i r θ).cos, derivative2_cos, derivative_cos]
    by_cases hj : j = i
    · subst j
      simp [dir]
      ring
    · simp [dir, hj, Ne.symm hj]
  unfold negLap
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {Ω : Set (Space d)}

open Real

/-- Multiplying by the oscillatory factor preserves the interior support. -/
def wave (χ : Test Ω) (i : Fin d) (r θ : ℝ) : Test Ω where
  f := χ.f * fun y => cos (phase i r θ y)
  smooth := χ.smooth.mul (phase_smooth i r θ).cos
  compact := χ.compact.mul_right
  inside := tsupport_mul_subset_left.trans χ.inside

theorem point_mass (χ : Test Ω) (i : Fin d) (r : ℝ) (x : Space d) :
    (wave χ i r 0).f x ^ 2 + (wave χ i r (π/2)).f x ^ 2 = χ.f x ^ 2 := by
  simp only [wave, Pi.mul_apply, phase, sub_zero, cos_sub_pi_div_two, mul_pow]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]

theorem point_defect (χ : Test Ω) (i : Fin d) (r : ℝ) (x : Space d) :
    (negLap (wave χ i r 0).f x - r ^ 2 * (wave χ i r 0).f x) ^ 2 +
      (negLap (wave χ i r (π/2)).f x - r ^ 2 * (wave χ i r (π/2)).f x) ^ 2 =
    negLap χ.f x ^ 2 + (2 * r * partialD i χ.f x) ^ 2 := by
  have eq (θ : ℝ) : negLap (wave χ i r θ).f x - r ^ 2 * (wave χ i r θ).f x =
      negLap χ.f x * cos (phase i r θ x) + 2 * r * partialD i χ.f x * sin (phase i r θ x) :=
    residual χ.smooth i r θ x
  rw [eq, eq]
  simp only [phase, sub_zero, cos_sub_pi_div_two, sin_sub_pi_div_two]
  have rot (a b t : ℝ) : (a * cos t + b * sin t) ^ 2 + (a * sin t + b * -cos t) ^ 2 =
      a ^ 2 + b ^ 2 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (cos t ^ 2 + sin t ^ 2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  exact rot _ _ _

end Kirchhoff.Weights.Domains.Quasimode

namespace Kirchhoff.Weights.Domains.Quasimode

open MeasureTheory Real Set

variable {d : ℕ} {Ω : Set (Space d)}

/-- The cutoff only requires a nonempty open set. -/
theorem exists_cutoff (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ χ : Test Ω, 0 < ‖χ.val‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let b : ContDiffBump x := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let χ : Test Ω := ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hball⟩
  refine ⟨χ, sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
  intro hz
  have heq := χ.val_ae.symm
  rw [hz] at heq
  have hzero : χ.f =ᵐ[μ Ω] (0 : Space d → ℝ) := heq.trans (Lp.coeFn_zero ℝ 2 (μ Ω))
  have hx0 : b x = 0 :=
    Measure.eqOn_open_of_ae_eq hzero hΩ χ.smooth.continuous.continuousOn
      continuous_zero.continuousOn hx
  exact one_ne_zero
    ((b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)).symm.trans hx0)

private theorem norm_sq (f : H Ω) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem norm_sq_pair (f g : H Ω) :
    ‖f‖ ^ 2 + ‖g‖ ^ 2 = ∫ x, f x ^ 2 + g x ^ 2 ∂μ Ω := by
  rw [norm_sq, norm_sq, integral_add (Lp.memLp f).integrable_sq (Lp.memLp g).integrable_sq]

/-- Exact mass, without dividing by the mass of either component. -/
theorem mass (χ : Test Ω) (i : Fin d) (r : ℝ) :
    ‖(wave χ i r 0).val‖ ^ 2 + ‖(wave χ i r (π/2)).val‖ ^ 2 = ‖χ.val‖ ^ 2 := by
  rw [norm_sq_pair, norm_sq]
  apply integral_congr_ae
  filter_upwards [(wave χ i r 0).val_ae, (wave χ i r (π/2)).val_ae, χ.val_ae]
    with x h₁ h₂ hχ
  rw [h₁, h₂, hχ, point_mass]

/-- The residual at spectral parameter `r²`. -/
def defect (φ : Test Ω) (r : ℝ) : H Ω := φ.laplacian.val - r ^ 2 • φ.val

theorem defect_ae (φ : Test Ω) (r : ℝ) :
    (defect φ r : Space d → ℝ) =ᵐ[μ Ω] (fun x => negLap φ.f x - r ^ 2 * φ.f x) := by
  filter_upwards [Lp.coeFn_sub φ.laplacian.val (r ^ 2 • φ.val),
    Lp.coeFn_smul (r ^ 2) φ.val, φ.laplacian.val_ae, φ.val_ae] with x hsub hsm hL hφ
  rw [defect, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hL, hφ]
  rfl

/-- Exact `L²` identity for the two residuals. -/
theorem defect_sq (χ : Test Ω) (i : Fin d) (r : ℝ) :
    ‖defect (wave χ i r 0) r‖ ^ 2 + ‖defect (wave χ i r (π/2)) r‖ ^ 2 =
      ‖χ.laplacian.val‖ ^ 2 + ‖(2 * r) • (χ.der i).val‖ ^ 2 := by
  rw [norm_sq_pair, norm_sq_pair]
  apply integral_congr_ae
  filter_upwards [defect_ae (wave χ i r 0) r, defect_ae (wave χ i r (π/2)) r,
    χ.laplacian.val_ae, Lp.coeFn_smul (2 * r) (χ.der i).val, (χ.der i).val_ae]
    with x h₁ h₂ hL hsm hd
  rw [h₁, h₂, hL, hsm, Pi.smul_apply, hd]
  exact point_defect χ i r x

/-- A constant independent of `r` bounds the squared residual divided by `r²`. -/
theorem defect_bound (χ : Test Ω) (i : Fin d) {r : ℝ} (hr : 1 ≤ r) :
    ‖defect (wave χ i r 0) r‖ ^ 2 + ‖defect (wave χ i r (π/2)) r‖ ^ 2 ≤
      r ^ 2 * (‖χ.laplacian.val‖ ^ 2 + 4 * ‖(χ.der i).val‖ ^ 2) := by
  rw [defect_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr)) ?_
  exact le_of_eq (by ring)

end Kirchhoff.Weights.Domains.Quasimode

namespace Kirchhoff.Weights.Domains

open Quasimode Real

variable {d : ℕ} {Ω : Set (Space d)}

/-- Every self-adjoint realization containing the compactly supported smooth
tests has relatively dense high positive frequencies. There is no compactness,
boundary regularity, or assumption of a pure point spectrum. -/
theorem relativelyDense_of_laplacian_on_tests (hd : 0 < d)
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (A : H Ω →ₗ.[ℝ] H Ω) (hA : IsSelfAdjoint A)
    (hLap : ∀ φ : Test Ω, (φ.val, φ.laplacian.val) ∈ A.graph) :
    RelativelyDense (frequencySpectrum A) := by
  obtain ⟨χ, hχ⟩ := exists_cutoff hΩ hne
  let i : Fin d := ⟨0, hd⟩
  let k := ‖χ.laplacian.val‖ ^ 2 + 4 * ‖(χ.der i).val‖ ^ 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hp : 0 < (k + 1) / ‖χ.val‖ ^ 2 := div_pos (by linarith) hχ
  apply relativelyDense_of_test_pair hA (Real.sqrt_pos.mpr hp)
  intro r hr
  refine ⟨_, _, _, _, hLap (wave χ i r 0), hLap (wave χ i r (π/2)), ?_, ?_⟩
  · rwa [mass]
  · rw [mass, mul_pow, Real.sq_sqrt hp.le, mul_right_comm,
      div_mul_cancel₀ _ hχ.ne']
    refine (defect_bound χ i hr).trans ?_
    change r ^ 2 * k ≤ (k + 1) * r ^ 2
    nlinarith [sq_nonneg r]

end Kirchhoff.Weights.Domains
