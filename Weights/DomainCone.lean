module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite smoothness at the vertex of a scaled compact kernel

The derivative on the positive half-space is another scaled kernel of
degree one less. At the closed negative half-space the uniform estimate
by the degree power gives the correct derivative, including the vertex.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open Set Filter Function Asymptotics
open scoped ContDiff Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : ℕ} {η : E → F} {p : ℝ × E}

def cone (m : ℕ) (η : E → F) (p : ℝ × E) : F :=
  if 0 < p.1 then p.1 ^ m • η (p.1⁻¹ • p.2) else 0

private theorem cone_local (hp : 0 < p.1) (m : ℕ) (η : E → F) :
    cone m η =ᶠ[𝓝 p] fun q : ℝ × E => q.1 ^ m • η (q.1⁻¹ • q.2) := by
  filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hp)] with q hq
  exact ite_eq_left hq

private theorem cone_bound (hη : Continuous η) (hc : HasCompactSupport η)
    (hp : p.1 ≤ 0) (m : ℕ) :
    ∃ C : ℝ, ∀ q : ℝ × E, ‖cone m η q‖ ≤ C * ‖q - p‖ ^ m := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hη
  have hc₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨C, fun q => ?_⟩
  unfold cone
  split
  next h =>
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos h, mul_comm]
    have hq : q.1 ≤ ‖q - p‖ := calc
      _ ≤ q.1 - p.1 := by linarith
      _ ≤ ‖(q - p).1‖ := le_abs_self _
      _ ≤ _ := norm_fst_le _
    exact mul_le_mul (hC _) (pow_le_pow_left₀ h.le hq m) (pow_nonneg h.le _) hc₀
  next => rw [norm_zero]; exact mul_nonneg hc₀ (by positivity)

private theorem cone_continuous (hm : 0 < m) (hη : Continuous η)
    (hc : HasCompactSupport η) : Continuous (cone m η) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : 0 < p.1
  · have h : ContinuousAt (fun q : ℝ × E => q.1 ^ m • η (q.1⁻¹ • q.2)) p :=
      (continuousAt_fst.pow _).smul
        (hη.continuousAt.comp ((continuousAt_fst.inv₀ hp.ne').smul continuousAt_snd))
    exact h.congr (cone_local hp m η).symm
  obtain ⟨C, hC⟩ := cone_bound hη hc (le_of_not_gt hp) m
  rw [ContinuousAt, show cone m η p = 0 from ite_eq_right hp, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hC
  simpa [zero_pow hm.ne'] using
    (continuousAt_const (y := C)).tendsto.mul
      (((continuousAt_id (x := p)).sub (continuousAt_const (y := p))).norm.pow m).tendsto

private theorem cone_deriv_zero (hm : 1 < m) (hη : Continuous η)
    (hc : HasCompactSupport η) (hp : ¬0 < p.1) :
    HasFDerivAt (cone m η) (0 : ℝ × E →L[ℝ] F) p := by
  obtain ⟨C, hC⟩ := cone_bound hη hc (le_of_not_gt hp) m
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id hm)
  refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun q => ?_⟩
  simpa [show cone m η p = 0 from ite_eq_right hp, Real.norm_eq_abs, abs_of_nonneg] using hC (p + q)

private def nextCone (m : ℕ) (η : E → F) (z : E) : ℝ × E →L[ℝ] F :=
  (fderiv ℝ η z).comp
    (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight z)
    + (ContinuousLinearMap.fst ℝ ℝ E).smulRight ((m : ℝ) • η z)

private theorem nextCone_smooth (m : ℕ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (nextCone m η) := by
  exact ((hη.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiff_const.sub (contDiff_const.smulRight contDiff_id))).add
      (contDiff_const.smulRight (contDiff_const.smul hη))

private theorem nextCone_compact (m : ℕ) (hc : HasCompactSupport η) :
    HasCompactSupport (nextCone m η) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (support_subset_iff'.mpr ?_) (isClosed_tsupport _)
  intro z hz
  simp [nextCone, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

private theorem cone_deriv_pos (hm : 1 < m) (hη : ContDiff ℝ ∞ η) (hp : 0 < p.1) :
    HasFDerivAt (cone m η) (cone (m-1) (nextCone m η) p) p := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p h1
  have hφ := hi.smul h2
  have h := (h1.pow m).smul
    (((hη.differentiable (by simp)) (p.1⁻¹ • p.2)).hasFDerivAt.comp p hφ)
  apply HasFDerivAt.congr_of_eventuallyEq _ (cone_local hp m η)
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro q
  have ha : p.1 ^ m * p.1⁻¹ = p.1 ^ (m-1) := by
    rw [← div_eq_mul_inv, div_eq_iff hp.ne', ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hb : (-(p.1 ^ 2)⁻¹ * q.1) • p.2 = p.1⁻¹ • -(q.1 • p.1⁻¹ • p.2) := by
    rw [smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring
  let z := p.1⁻¹ • p.2
  let D := fderiv ℝ η z
  rw [cone, ite_eq_left hp]
  change p.1 ^ (m - 1) • (D (q.2 - q.1 • z) + q.1 • (m : ℝ) • η z) =
    p.1 ^ m • D (p.1⁻¹ • q.2 + (-(p.1 ^ 2)⁻¹ * q.1) • p.2) +
      ((m • p.1 ^ (m - 1)) * q.1) • η z
  rw [hb, ← smul_add, ← sub_eq_add_neg, map_smul, smul_smul (p.1 ^ m), ha,
    smul_add, smul_smul (p.1 ^ (m-1)) q.1, smul_smul (p.1 ^ (m-1) * q.1) (m : ℝ),
    nsmul_eq_mul, show p.1 ^ (m-1) * q.1 * (m : ℝ) = (m : ℝ) * p.1 ^ (m-1) * q.1 by ring]

theorem contDiff_cone {k : ℕ} (hm : k < m) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) : ContDiff ℝ k (cone m η) := by
  induction k generalizing F m with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact cone_continuous hm hη.continuous hc
  | succ k ih =>
    have hd (p : ℝ × E) : HasFDerivAt (cone m η) (cone (m-1) (nextCone m η) p) p := by
      by_cases hp : 0 < p.1
      · exact cone_deriv_pos (by omega) hη hp
      rw [show cone (m-1) (nextCone m η) p = 0 from ite_eq_right hp]
      exact cone_deriv_zero (by omega) hη.continuous hc hp
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hd p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (cone m η) = cone (m-1) (nextCone m η) from
      funext fun p => (hd p).fderiv]
    exact ih (by omega) (nextCone_smooth m hη) (nextCone_compact m hc)

end Kirchhoff.Weights.Domains.Radial
