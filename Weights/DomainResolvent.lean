module

public import Weights.DomainWeyl

/-!
# From a nonnegative operator to a bounded positive contraction

The inverse at minus one has three uses. Its domain is the whole
ambient Hilbert space, its range is the original operator domain, and
its unit quasimodes include the transformed positive frequencies.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →ₗ.[ℝ] E}

theorem OperatorNonnegative.shift_estimate (hn : OperatorNonnegative A)
    {x z : E} (h : (x, z) ∈ A.graph) : ‖x‖ ≤ ‖z + x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real]
  linarith [hn x z h, sq_nonneg ‖z‖]

variable [CompleteSpace E]

theorem exists_shiftedInverse (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    ∃ R, IsRealResolvent A (-1) R := by
  apply exists_resolvent_of_lower_bound hA (zero_le_one' ℝ)
  intro x z hx
  rw [neg_one_smul, sub_neg_eq_add, one_mul]
  exact hn.shift_estimate hx

/-- A canonical bounded inverse of I+A. -/
def shiftedInverse (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) : E →L[ℝ] E :=
  Classical.choose (exists_shiftedInverse hA hn)

theorem shiftedInverse_spec (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    IsRealResolvent A (-1) (shiftedInverse hA hn) :=
  Classical.choose_spec (exists_shiftedInverse hA hn)

theorem shiftedInverse_graph (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x z : E) :
    (x, z) ∈ A.graph ↔ shiftedInverse hA hn (z + x) = x := by
  rw [(shiftedInverse_spec hA hn).graph_iff, neg_one_smul, sub_neg_eq_add]

theorem shiftedInverse_symm (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x y : E) :
    ⟪shiftedInverse hA hn x, y⟫_ℝ = ⟪x, shiftedInverse hA hn y⟫_ℝ :=
  ((shiftedInverse_spec hA hn).symmetric hA x y).symm

theorem shiftedInverse_pos (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) :
    0 ≤ ⟪shiftedInverse hA hn x, x⟫_ℝ := by
  have h := hn _ _ ((shiftedInverse_spec hA hn).right x)
  rw [neg_one_smul, ← sub_eq_add_neg, inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm]
  exact le_trans (sq_nonneg _) (sub_nonneg.mp h)

theorem shiftedInverse_bound (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) :
    ‖shiftedInverse hA hn x‖ ≤ ‖x‖ := by
  have h := hn.shift_estimate ((shiftedInverse_spec hA hn).right x)
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_add_cancel] at h

theorem shiftedInverse_le (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    ‖shiftedInverse hA hn‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact shiftedInverse_bound hA hn x

theorem shiftedInverse_injective (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    Function.Injective (shiftedInverse hA hn) := by
  intro x y h
  exact sub_eq_zero.mp ((shiftedInverse_spec hA hn).eq_zero_of_apply_eq_zero
    (by rw [map_sub, h, sub_self]))

theorem shiftedInverse_range (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    Set.range (shiftedInverse hA hn) = (A.domain : Set E) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearPMap.mem_domain_iff.mpr ⟨_, (shiftedInverse_spec hA hn).right y⟩
  · intro hx
    obtain ⟨z, hz⟩ := LinearPMap.mem_domain_iff.mp hx
    exact ⟨_, (shiftedInverse_graph hA hn _ _).mp hz⟩

/-- Spectral values of a nonnegative operator are nonnegative. -/
theorem operatorSpectrum_nonnegative (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {s : ℝ} (hs : s ∈ operatorSpectrum A) : 0 ≤ s := by
  by_contra! h
  obtain ⟨x, z, hx, hnorm, herr⟩ := operatorSpectrum_unit_quasimode hA hs (neg_pos.mpr h)
  have hh := norm_inner_le_norm (𝕜 := ℝ) (z - s • x) x
  rw [hnorm, mul_one, Real.norm_eq_abs, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hnorm] at hh
  linarith [(le_abs_self _).trans hh, hn _ _ hx]

/-- Quasimodes of A yield quasimodes of the bounded transform. -/
theorem shiftedInverse_quasimode (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {s : ℝ} (hs : s ∈ operatorSpectrum A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ = 1 ∧
      ‖shiftedInverse hA hn x - (1 + s)⁻¹ • x‖ < ε := by
  have hs0 := operatorSpectrum_nonnegative hA hn hs
  have hp : 0 < 1 + s := by linarith
  obtain ⟨x, z, hx, hx1, herr⟩ := operatorSpectrum_unit_quasimode hA hs (mul_pos hp hε)
  let R := shiftedInverse hA hn
  have hz : R (z + x) = x := (shiftedInverse_graph hA hn _ _).mp hx
  have hid : R (z - s • x) = x - (1 + s) • R x := by
    rw [map_add] at hz
    rw [map_sub, map_smul, add_smul, one_smul]
    have h' : R z = x - R x := eq_sub_of_add_eq hz
    rw [h']
    module
  have hu : ‖x - (1 + s) • R x‖ < (1 + s) * ε := by
    rw [← hid]
    exact (shiftedInverse_bound hA hn _).trans_lt herr
  refine ⟨x, hx1, ?_⟩
  change ‖R x - (1 + s)⁻¹ • x‖ < ε
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← norm_smul_of_nonneg hp.le, smul_sub, smul_inv_smul₀ hp.ne', norm_sub_rev]
  exact hu

end Kirchhoff.Weights
