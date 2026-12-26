module

public import Damping.FrictionOperator
public import Damping.SpectralModel
public import Damping.SpectralResolvent

@[expose] public section

/-!
# The real L² spectral model of the string

To apply the spectral representation theorems, we need an isometry
onto a space of measurable functions. No eigenvector is assigned to
frequency zero. The operator is the closure of the classical Dirichlet
Laplacian by `Friction.laplacian_graph`.
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff MeasureTheory
open scoped RealInnerProductSpace

theorem sine_mem (x : Dirichlet.H) :
    MemLp (⇑(sineBasis.repr x)) 2 Measure.count := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
  simpa only [Real.norm_eq_abs,sq_abs] using
    (Friction.count_integral_of_hasSum (fun _ => sq_nonneg _)
      (Dirichlet.hasSum_repr_sq sineBasis x)).1

def sineVector (x : Dirichlet.H) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (sine_mem x).toLp _

theorem sineVector_apply (x : Dirichlet.H) (n : ℕ) :
    sineVector x n = sineBasis.repr x n :=
  Measure.ae_count_iff.mp (sine_mem x).coeFn_toLp n

def sineInto : Dirichlet.H →ₗᵢ[ℝ] Lp ℝ 2 (Measure.count : Measure ℕ) where
  toFun := sineVector
  map_add' x y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (sineVector x) (sineVector y)] with n hn
    rw [hn]
    simp only [sineVector_apply,map_add,FunLike.coe_add,Pi.add_apply]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (sineVector x)] with n hn
    rw [RingHom.id_apply,hn]
    simp only [sineVector_apply,map_smul,FunLike.coe_smul,Pi.smul_apply]
  norm_map' x := by
    change ‖sineVector x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,sineVector_apply,Real.norm_eq_abs,sq_abs]
    exact (Friction.count_integral_of_hasSum (fun _ => sq_nonneg _)
      (Dirichlet.hasSum_repr_sq sineBasis x)).2

theorem sineOnto : Function.Surjective sineInto := by
  intro F
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hs : Summable (fun n : ℕ => F n ^ 2) := by
    have hh : Summable (fun n => ‖F n‖ ^ 2) := (integrable_count_iff.mp hi).of_norm
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  obtain ⟨x,hx⟩ := Dirichlet.repr_onto sineBasis (a := fun n => F n) hs
  exact ⟨x,Lp.ext (Measure.ae_count_iff.mpr fun n => (sineVector_apply x n).trans (hx n))⟩

/-- The onto Dirichlet transform on counting measure, indexed by n+1. -/
def sineModel : Dirichlet.H ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.count : Measure ℕ) :=
  LinearIsometryEquiv.ofSurjective sineInto sineOnto

theorem sineModel_apply (x : Dirichlet.H) (n : ℕ) :
    sineModel x n = sineBasis.repr x n := sineVector_apply x n

theorem sineModel_power {q : ℝ} {x y : Dirichlet.H} :
    Spectral.Multiplies sineModel (fun n => freq n ^ (2*q)) x y ↔ Dirichlet.Power q x y := by
  simp only [Spectral.Multiplies,Measure.ae_count_iff,sineModel_apply,
    Dirichlet.Power,Dirichlet.Diagonal,smul_eq_mul]

theorem sineModel_represents :
    Spectral.Represents (Friction.powerOperator 1) sineModel freq := by
  refine ⟨measurable_of_countable _,fun n => (freq_pos n).le,fun x y => ?_⟩
  rw [Friction.powerOperator_graph]
  simp only [Measure.ae_count_iff,sineModel_apply,Dirichlet.Power,Dirichlet.Diagonal,
    mul_one,Real.rpow_two,smul_eq_mul]

theorem laplacian_nonnegative : Spectral.Nonnegative (Friction.powerOperator 1) :=
  fun x => (sq_nonneg _).trans (Friction.powerOperator_positive zero_le_one x)

end Damping.Terminal
