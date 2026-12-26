module

public import Weights.BoundaryRegularGradient
public import Weights.DomainLaplacian

/-!
# The actual Kirchhoff coefficient on an arbitrary Euclidean open set

For a smooth interior representative the strain is the Lebesgue integral
of the sum of the squares of its coordinate derivatives. This also proves
integrability when the domain is unbounded or has irregular boundary.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {u v : H Ω}
  {f : Space d → ℝ}

def gradSquare (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i, partialD i f x ^ 2

theorem gradient_integral (ho : IsOpen Ω) (h : (u,v) ∈ (laplacian Ω b).graph)
    (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f Ω) :
    Integrable (gradSquare f) (μ Ω) ∧ (∫ x in Ω, gradSquare f x) = ⟪v,u⟫ := by
  obtain ⟨g,hg,hv⟩ := laplacian_strain ho h
  have hrep (i : Fin d) := gradient_ae_partialD_open ho hg he hf i
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun x => partialD i f x ^ 2) (μ Ω) :=
    ((memLp_congr_ae (hrep i)).mpr (Lp.memLp (g i))).integrable_sq
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold gradSquare
  rw [integral_finsetSum _ hi,hv,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hrep i] with x hx
  simp only [RCLike.inner_apply,hx,conj_trivial,sq]

/-- Pointwise form of a strong equation on the support of the measure.
The third term may for instance be the image of the time derivative
under the damping operator. -/
theorem strong_equation_ae {a w : H Ω} {c : ℝ} {A W V : Space d → ℝ}
    (ha : A =ᵐ[μ Ω] a) (hw : W =ᵐ[μ Ω] w) (hv : V =ᵐ[μ Ω] v)
    (h : a + (2 : ℝ) • w + c • v = 0) :
    (fun x => A x + 2 * W x + c * V x) =ᵐ[μ Ω] (fun _ => 0) := by
  have he : (a + (2 : ℝ) • w + c • v : H Ω) =ᵐ[μ Ω] (fun _ => 0) := by
    rw [h]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [ha,hw,hv,Lp.coeFn_add (a + (2 : ℝ) • w) (c • v),
    Lp.coeFn_add a ((2 : ℝ) • w),Lp.coeFn_smul (2 : ℝ) w,Lp.coeFn_smul c v,he]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simpa only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h₈

end Kirchhoff.Weights.Domains
