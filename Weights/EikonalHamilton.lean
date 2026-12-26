module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The homogeneous Hamiltonian for the eikonal equation

Using the square root of the cometric gives a degree-one Hamiltonian.
Euler's identity then implies the infinitesimal conservation law for
the canonical one-form, with no choice of coordinates for the momenta.
-/

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Eikonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hamiltonian vector field in Euclidean position-momentum coordinates. -/
def field (H : E × E → ℝ) (z : E × E) : E × E :=
  ((toDual ℝ E).symm (fderiv ℝ H z ∘L ContinuousLinearMap.inr ℝ E E),
   -((toDual ℝ E).symm (fderiv ℝ H z ∘L ContinuousLinearMap.inl ℝ E E)))

variable {H : E × E → ℝ} {z : E × E}

theorem smooth_field (h : ContDiffAt ℝ ∞ H z) : ContDiffAt ℝ ∞ (field H) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) z := h.fderiv_right (by simp)
  have ht : ContDiff ℝ ∞ ((toDual ℝ E).symm : StrongDual ℝ E → E) :=
    LinearIsometryEquiv.contDiff _
  exact (ht.contDiffAt.comp z (hd.clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ E E)))).prodMk
    (ht.contDiffAt.comp z (hd.clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E E)))).neg

theorem field_pairing (H : E × E → ℝ) (z v : E × E) :
    fderiv ℝ H z v = ⟪(field H z).1, v.2⟫ - ⟪(field H z).2, v.1⟫ := by
  simp only [field, inner_neg_left, toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, sub_neg_eq_add, ← map_add]
  simp

/-- An identity for the first variation of a characteristic. -/
theorem canonical_derivative {F : E × E → E × E} (hF : DifferentiableAt ℝ F z)
    (hH : DifferentiableAt ℝ H z) (hf : F z = field H z)
    (he : ∀ᶠ w in 𝓝 z, ⟪w.2, (F w).1⟫ = H w) (v : E × E) :
    ⟪z.2, (fderiv ℝ F z v).1⟫ + ⟪(F z).2, v.1⟫ = 0 := by
  have hp := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ
    (hasFDerivAt_fst.comp z hF.hasFDerivAt)
  have h := DFunLike.congr_fun
    (hp.unique (hH.hasFDerivAt.congr_of_eventuallyEq he)) v
  change ⟪z.2, (fderiv ℝ F z v).1⟫ + ⟪v.2, (F z).1⟫ = fderiv ℝ H z v at h
  rw [field_pairing, ← hf, real_inner_comm (F z).1 v.2] at h
  linarith only [h]

omit [CompleteSpace E] in
/-- The Hamiltonian of a contravariant metric. -/
def speed (G : E → E →L[ℝ] E) (z : E × E) : ℝ :=
  Real.sqrt ⟪G z.1 z.2, z.2⟫

variable {G : E → E →L[ℝ] E}

omit [CompleteSpace E] in
theorem smooth_speed (hg : ContDiffAt ℝ ∞ G z.1) (hp : 0 < ⟪G z.1 z.2, z.2⟫) :
    ContDiffAt ℝ ∞ (speed G) z :=
  (((hg.comp z contDiffAt_fst).clm_apply contDiffAt_snd).inner ℝ
    contDiffAt_snd).sqrt hp.ne'

omit [CompleteSpace E] in
theorem speed_smul (G : E → E →L[ℝ] E) (z : E × E) {t : ℝ} (ht : 0 ≤ t) :
    speed G (z.1, t • z.2) = t * speed G z := by
  simp only [speed, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]

/-- Euler's identity evaluated in the momentum direction. -/
theorem euler (hd : DifferentiableAt ℝ (speed G) z) :
    ⟪z.2, (field (speed G) z).1⟫ = speed G z := by
  have hpath : HasDerivAt (fun t : ℝ => (z.1, t • z.2)) (0, z.2) 1 := by
    simpa only [one_smul] using
      HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) z.1) ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have hbase : DifferentiableAt ℝ (speed G) (z.1, (1 : ℝ) • z.2) := by
    simpa only [one_smul] using hd
  have hrad := hbase.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hpath
  have he : (speed G ∘ fun t : ℝ => (z.1, t • z.2)) =ᶠ[𝓝 1] fun t => t * speed G z := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact speed_smul G z ht.le
  have h := (hrad.congr_of_eventuallyEq he.symm).unique
    ((hasDerivAt_id' (1 : ℝ)).mul_const (speed G z))
  rw [real_inner_comm]
  simpa only [one_smul, Prod.mk.eta, one_mul, field_pairing, inner_zero_right, sub_zero] using h

omit [CompleteSpace E] in
theorem normalize_speed (h : 0 < ⟪G z.1 z.2, z.2⟫) :
    ⟪G z.1 ((speed G z)⁻¹ • z.2), (speed G z)⁻¹ • z.2⟫ = 1 := by
  have hp : 0 < speed G z := Real.sqrt_pos.2 h
  have hsq : speed G z ^ 2 = ⟪G z.1 z.2, z.2⟫ := Real.sq_sqrt h.le
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hsq]
  field_simp

end Kirchhoff.Weights.Eikonal
