module

public import Weights.DomainLaplacian
public import Mathlib.Topology.DenseEmbedding

/-!
# Ambient smooth tests for the two form domains

A smooth compactly supported function on the whole Euclidean space
restricts to a variational Neumann test. For a Dirichlet function the
usual integration by parts identity extends to these ambient tests by
density in the full graph norm.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)}

abbrev Probe (d : ℕ) := Test (univ : Set (Space d))

theorem mem (Ω : Set (Space d)) (φ : Probe d) : MemLp φ.f 2 (μ Ω) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) φ.compact).restrict _

def value (Ω : Set (Space d)) (φ : Probe d) : H Ω := (mem Ω φ).toLp φ.f

def vector (Ω : Set (Space d)) (φ : Probe d) : Grad Ω :=
  WithLp.toLp 2 (fun i => value Ω (φ.der i))

theorem value_ae (Ω : Set (Space d)) (φ : Probe d) :
    (value Ω φ : Space d → ℝ) =ᵐ[μ Ω] φ.f := (mem Ω φ).coeFn_toLp

theorem inner_value (φ : Probe d) (u : H Ω) :
    ⟪u,value Ω φ⟫ = ∫ x, φ.f x * u x ∂μ Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae Ω φ] with x hx
  simp only [RCLike.inner_apply,hx,conj_trivial]

theorem paired_test (φ : Probe d) (η : Test Ω) :
    ⟪value Ω φ,η.val⟫ = ∫ x, η.f x * φ.f x := by
  rw [η.inner_val]
  refine (integral_congr_ae (μ := μ Ω) (g := fun x => η.f x * φ.f x) ?_).trans ?_
  · filter_upwards [value_ae Ω φ] with x hx
    rw [hx]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@η.inside x) hx),zero_mul]

theorem weak (Ω : Set (Space d)) (φ : Probe d) :
    IsWeakGradient (value Ω φ) (vector Ω φ) := by
  intro η i
  let η' : Probe d := ⟨η.f,η.smooth,η.compact,subset_univ _⟩
  have hh := φ.by_parts η' i
  rw [Test.inner_test,Test.inner_test] at hh
  change ⟪value Ω (φ.der i),η.val⟫ = _
  rw [paired_test,paired_test]
  exact hh

def neumann (Ω : Set (Space d)) (φ : Probe d) : EnergySpace Ω .neumann :=
  ⟨WithLp.toLp 2 (value Ω φ,vector Ω φ),by rw [gradientSpace_neumann]; exact weak Ω φ⟩

theorem dirichlet (u : EnergySpace Ω .dirichlet) (φ : Probe d) (i : Fin d) :
    ⟪embedding Ω .dirichlet u,value Ω (φ.der i)⟫ =
    -⟪gradient Ω .dirichlet u i,value Ω φ⟫ := by
  refine (Test.denseRange_toV Ω).induction_on
    (p := fun v => ⟪embedding Ω .dirichlet v,value Ω (φ.der i)⟫ =
      -⟪gradient Ω .dirichlet v i,value Ω φ⟫) u ?_ ?_
  · apply isClosed_eq
    · exact (embedding Ω .dirichlet).continuous.inner continuous_const
    · exact (((PiLp.continuous_apply _ _ i).comp
        (gradient Ω .dirichlet).continuous).inner continuous_const).neg
  · intro η
    change ⟪η.val,value Ω (φ.der i)⟫ = -⟪(η.der i).val,value Ω φ⟫
    rw [real_inner_comm _ η.val,real_inner_comm _ (η.der i).val]
    exact weak Ω φ η i

/-- Integration of an ambient derivative without a boundary term. -/
theorem integral_derivative (φ : Probe d) (i : Fin d) :
    (∫ x, partialD i φ.f x) = 0 := by
  have hi : Integrable φ.f :=
    φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact
  have hi' : Integrable (fun x => fderiv ℝ φ.f x (dir i)) :=
    (φ.der i).smooth.continuous.integrable_of_hasCompactSupport (φ.der i).compact
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := φ.f) (v := dir i)
    (by simp) (by simpa only [one_mul] using hi') (by simpa only [one_mul] using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => φ.smooth.differentiable (by simp) x)
  simpa [partialD] using h

end Kirchhoff.Weights.Domains.TraceBoundary
