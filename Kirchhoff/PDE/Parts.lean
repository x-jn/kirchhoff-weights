module

public import Kirchhoff.PDE.Sine
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# Dirichlet integration by parts

On the closed interval the derivatives in the integration by parts formula
are one-sided at the endpoints. On the open interval they coincide with the
ordinary derivatives used in the differential equation.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff Interval

noncomputable section

namespace Kirchhoff

variable {f : ℝ → ℝ}

/-- The second derivative along the closed string agrees in the interior with
the differential operator in the equation, up to the sign of the Laplacian. -/
theorem laplacian_eq_neg_derivWithin {x : ℝ} (hx : x ∈ Ioo 0 π) :
    laplacian f x = -derivWithin (derivWithin f (Icc 0 π)) (Icc 0 π) x := by
  have he : derivWithin f (Icc 0 π) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  rw [laplacian, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), he.deriv_eq]

private theorem contDiffOn_derivWithin (hf : ContDiffOn ℝ 2 f (Icc 0 π)) :
    ContDiffOn ℝ 1 (derivWithin f (Icc 0 π)) (Icc 0 π) :=
  hf.derivWithin (uniqueDiffOn_Icc pi_pos) (by norm_num)

theorem memLp_laplacian (hf : ContDiffOn ℝ 2 f (Icc 0 π)) :
    MemLp (laplacian f) 2 (volume.restrict (Ioo 0 π)) := by
  have h := ((contDiffOn_derivWithin hf).continuousOn_derivWithin
    (uniqueDiffOn_Icc pi_pos) le_rfl).neg
  have hc : ContinuousOn (laplacian f) (Ioo 0 π) :=
    (h.mono Ioo_subset_Icc_self).congr fun _ hx => laplacian_eq_neg_derivWithin hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [laplacian_eq_neg_derivWithin hx]
  exact hC x (Ioo_subset_Icc_self hx)

variable {g : ℝ → ℝ}

/-- Green's identity on the interval. Only the undifferentiated test function
has to vanish at the endpoints. -/
theorem integral_mul_laplacian (hf : ContDiffOn ℝ 1 f (Icc 0 π))
    (hg : ContDiffOn ℝ 2 g (Icc 0 π)) (h₀ : f 0 = 0) (hπ : f π = 0) :
    (∫ x in Ioo 0 π, f x * laplacian g x) = ∫ x in Ioo 0 π, deriv f x * deriv g x := by
  have hdg := contDiffOn_derivWithin hg
  have hdf : ∀ x ∈ [[(0 : ℝ), π]],
      HasDerivWithinAt f (derivWithin f (Icc 0 π) x) [[(0 : ℝ), π]] x := by
    rw [uIcc_of_le pi_pos.le]
    exact fun x hx => (hf.differentiableOn_one x hx).hasDerivWithinAt
  have hddg : ∀ x ∈ [[(0 : ℝ), π]],
      HasDerivWithinAt (derivWithin g (Icc 0 π))
        (derivWithin (derivWithin g (Icc 0 π)) (Icc 0 π) x) [[(0 : ℝ), π]] x := by
    rw [uIcc_of_le pi_pos.le]
    exact fun x hx => (hdg.differentiableOn_one x hx).hasDerivWithinAt
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hdf hddg
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc pi_pos) le_rfl).intervalIntegrable_of_Icc
      pi_pos.le)
    ((hdg.continuousOn_derivWithin (uniqueDiffOn_Icc pi_pos) le_rfl).intervalIntegrable_of_Icc
      pi_pos.le)
  simp only [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
    h₀, hπ, zero_mul, sub_zero, zero_sub] at parts
  calc
    _ = -(∫ x in Ioo 0 π, f x * derivWithin (derivWithin g (Icc 0 π)) (Icc 0 π) x) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [laplacian_eq_neg_derivWithin hx, mul_neg]
    _ = _ := by
      rw [parts, neg_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]


theorem strain_eq_integral_mul_laplacian (hf : ContDiffOn ℝ 2 f (Icc 0 π))
    (h₀ : f 0 = 0) (hπ : f π = 0) :
    strain f = ∫ x in Ioo 0 π, f x * laplacian f x := by
  rw [integral_mul_laplacian (hf.of_le (by norm_num)) hf h₀ hπ, strain]
  simp only [sq]

/-- Symmetry of the Dirichlet differential operator on smooth functions. -/
theorem integral_laplacian_mul (hf : ContDiffOn ℝ 2 f (Icc 0 π))
    (hg : ContDiffOn ℝ 2 g (Icc 0 π)) (hf₀ : f 0 = 0) (hfπ : f π = 0)
    (hg₀ : g 0 = 0) (hgπ : g π = 0) :
    (∫ x in Ioo 0 π, laplacian f x * g x) = ∫ x in Ioo 0 π, f x * laplacian g x := by
  simp_rw [mul_comm (laplacian f _)]
  rw [integral_mul_laplacian (hg.of_le (by norm_num)) hf hg₀ hgπ,
    integral_mul_laplacian (hf.of_le (by norm_num)) hg hf₀ hfπ]
  simp_rw [mul_comm (deriv g _)]

/-- Diagonal action of the Dirichlet Laplacian in normalized sine coordinates. -/
theorem coeff_laplacian (hf : ContDiffOn ℝ 2 f (Icc 0 π))
    (h₀ : f 0 = 0) (hπ : f π = 0) (n : ℕ) :
    coeff (laplacian f) n = freq n ^ 2 * coeff f n := by
  unfold coeff
  rw [integral_laplacian_mul hf (contDiff_sine n).contDiffOn h₀ hπ (sine_zero n) (sine_pi n),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  simp only [laplacian_sine, mul_left_comm]

end Kirchhoff
