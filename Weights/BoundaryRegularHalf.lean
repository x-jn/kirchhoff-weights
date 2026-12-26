module

public import Weights.DomainPower
public import Weights.BoundaryRegularStrain

/-!
# Half powers and the physical strain

The cyclic isometry identifies the abstract squared norm of the square
root with the Dirichlet integral, without assuming any eigenbasis.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory
open scoped ContDiff RealInnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {x y z w : E} {p q : ℝ}

theorem HasSpectralPower.inner_add (hy : HasSpectralPower hA hn p x y)
    (hz : HasSpectralPower hA hn q x z) (hw : HasSpectralPower hA hn (p+q) x w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : ⟪y,z⟫ = ⟪w,x⟫ := by
  let T := shiftedInverse_unit hA hn
  obtain ⟨a,ha,rfl⟩ := hy
  obtain ⟨b,hb,rfl⟩ := hz
  obtain ⟨c,hc,rfl⟩ := hw
  let e := ContinuousMap.const I (1 : ℝ)
  have he := e.coeFn_toLp (p := 2) (𝕜 := ℝ) (T.scalarMeasure x)
  have hi := (T.cyclic x).inner_map_map c (ContinuousMap.toLp 2 (T.scalarMeasure x) ℝ e)
  rw [show T.cyclic x (ContinuousMap.toLp 2 (T.scalarMeasure x) ℝ e) = x from T.cyclic_one x] at hi
  rw [LinearIsometry.inner_map_map,hi,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb,hc,he] with t ht ht' ht'' he'
  rw [Real.inner_apply,Real.inner_apply,ht,ht',ht'',he']
  change resolventFrequency t ^ (2*p) * resolventFrequency t ^ (2*q) =
    resolventFrequency t ^ (2*(p+q)) * 1
  rw [mul_one,mul_add,Real.rpow_add_of_nonneg (resolventFrequency_nonneg t)
    (by positivity) (by positivity)]

theorem HasSpectralPower.half_norm_sq (hy : HasSpectralPower hA hn (1/2) x y)
    (hz : (x,z) ∈ A.graph) : ‖y‖ ^ 2 = ⟪z,x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  refine hy.inner_add hy ?_ (by norm_num) (by norm_num)
  rw [show (1 : ℝ)/2 + 1/2 = 1 by norm_num,hasSpectralPower_one]
  exact hz

namespace Domains

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {u v y : H Ω} {f : Space d → ℝ}

theorem gradient_integral_half (ho : IsOpen Ω) (h : (u,v) ∈ (laplacian Ω b).graph)
    (hy : HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b) (1/2) u y)
    (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f Ω) :
    Integrable (gradSquare f) (μ Ω) ∧ (∫ x in Ω, gradSquare f x) = ‖y‖ ^ 2 := by
  rw [hy.half_norm_sq h]
  exact gradient_integral ho h he hf

end Domains
end Kirchhoff.Weights
