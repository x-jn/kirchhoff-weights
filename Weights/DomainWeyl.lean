module

public import Weights.DomainForms
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The real Weyl criterion and the shifted inverse

A self-adjoint real operator is considered on its actual graph. A real
shift bounded below is onto by closedness and the orthogonality identity
for the adjoint. Consequently even a continuous spectral value has
arbitrarily accurate real unit quasimodes.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open scoped InnerProductSpace NNReal
open Set Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E} {s : ℝ}

/-- The map on the complete graph that takes a pair to the residual. -/
def graphShift (A : E →ₗ.[ℝ] E) (s : ℝ) : A.graph →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E - s • ContinuousLinearMap.fst ℝ E E).comp A.graph.subtypeL

omit [CompleteSpace E] in
theorem graphShift_apply (p : A.graph) : graphShift A s p = p.val.2 - s • p.val.1 := rfl

omit [CompleteSpace E] in
private theorem graphShift_anti {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x z : E, (x, z) ∈ A.graph → ‖x‖ ≤ C * ‖z - s • x‖) :
    AntilipschitzWith (Real.toNNReal (1 + C + |s| * C)) (graphShift A s) := by
  apply ContinuousLinearMap.antilipschitz_of_bound
  rintro ⟨⟨x, z⟩, hx⟩
  rw [Real.toNNReal_of_nonneg (by positivity)]
  change ‖(x, z)‖ ≤ (1 + C + |s| * C) * ‖z - s • x‖
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (h x z hx).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (abs_nonneg s) hC]) (norm_nonneg _))
  · calc
      _ = ‖(z - s • x) + s • x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - s • x‖ + ‖s • x‖ := norm_add_le _ _
      _ ≤ ‖z - s • x‖ + |s| * (C * ‖z - s • x‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h x z hx) (abs_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg hC (norm_nonneg (z - s • x))]

private theorem graphShift_dense (hA : IsSelfAdjoint A) {C : ℝ}
    (h : ∀ x z : E, (x, z) ∈ A.graph → ‖x‖ ≤ C * ‖z - s • x‖) :
    DenseRange (graphShift A s) := by
  let M := (graphShift A s).toLinearMap.range
  have hz : Mᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    have he : (y, s • y) ∈ A.graph := by
      have ha := LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain
      rw [LinearPMap.isSelfAdjoint_def.mp hA] at ha
      rw [ha, Submodule.mem_adjoint_iff]
      intro x z hx
      have hw : ⟪z - s • x, y⟫_ℝ = 0 :=
        (M.mem_orthogonal y).mp hy _ ⟨⟨(x, z), hx⟩, rfl⟩
      change ⟪z, y⟫_ℝ - ⟪x, s • y⟫_ℝ = 0
      rwa [inner_sub_left, real_inner_smul_left, ← real_inner_smul_right] at hw
    have hh := h _ _ he
    simpa using hh
  change Dense (M : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]

/-- An a priori inverse bound for a real shift of a self-adjoint operator
gives a genuine bounded two-sided inverse on the entire Hilbert space. -/
theorem exists_resolvent_of_lower_bound (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x z : E, (x, z) ∈ A.graph → ‖x‖ ≤ C * ‖z - s • x‖) :
    ∃ R, IsRealResolvent A s R := by
  let : CompleteSpace A.graph :=
    (show IsClosed (A.graph : Set (E × E)) from hA.isClosed).completeSpace_coe
  have hanti := graphShift_anti hC h
  have hclosed := hanti.isClosed_range (graphShift A s).uniformContinuous
  have hsurj : Surjective (graphShift A s) := by
    intro y
    have hy : y ∈ closure (range (graphShift A s)) := graphShift_dense hA h y
    rwa [hclosed.closure_eq] at hy
  let e := ContinuousLinearEquiv.ofBijective (graphShift A s)
    (LinearMap.ker_eq_bot.mpr hanti.injective) (LinearMap.range_eq_top.mpr hsurj)
  let R := ((ContinuousLinearMap.fst ℝ E E).comp A.graph.subtypeL).comp
    e.symm.toContinuousLinearMap
  refine ⟨R, ?_, ?_⟩
  · intro y
    have he : (e.symm y).val.2 - s • (e.symm y).val.1 = y := e.apply_symm_apply y
    change ((e.symm y).val.1, y + s • (e.symm y).val.1) ∈ A.graph
    rw [← sub_eq_iff_eq_add.mp he]
    exact (e.symm y).property
  · intro x z hx
    let p : A.graph := ⟨(x, z), hx⟩
    exact congrArg (fun q : A.graph => q.val.1) (e.symm_apply_apply p)

/-- Real Weyl criterion in relative residual form. -/
theorem mem_operatorSpectrum_iff (hA : IsSelfAdjoint A) :
    s ∈ operatorSpectrum A ↔
      ∀ ε : ℝ, 0 < ε → ∃ x z : E, (x, z) ∈ A.graph ∧ ‖z - s • x‖ < ε * ‖x‖ := by
  constructor
  · intro hs ε hε
    by_contra! h
    apply hs
    apply exists_resolvent_of_lower_bound hA (inv_nonneg.mpr hε.le)
    intro x z hx
    exact (le_inv_mul_iff₀ hε).mpr (h x z hx)
  · rintro h ⟨R, hR⟩
    have hp : 0 < 1 + ‖R‖ := by positivity
    obtain ⟨x, z, hx, hsmall⟩ := h _ (inv_pos.mpr hp)
    have he := (lt_inv_mul_iff₀ hp).mp hsmall
    linarith [hR.norm_le hx, norm_nonneg (z - s • x)]

/-- Every spectral point has real unit quasimodes in the operator domain. -/
theorem operatorSpectrum_unit_quasimode (hA : IsSelfAdjoint A)
    (hs : s ∈ operatorSpectrum A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x z : E, (x, z) ∈ A.graph ∧ ‖x‖ = 1 ∧ ‖z - s • x‖ < ε := by
  obtain ⟨x, z, hx, hsmall⟩ := (mem_operatorSpectrum_iff hA).mp hs ε hε
  have hxpos : 0 < ‖x‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg x)
    rw [hz, mul_zero] at hsmall
    exact (norm_nonneg _).not_gt hsmall
  refine ⟨‖x‖⁻¹ • x, ‖x‖⁻¹ • z, A.graph.smul_mem ‖x‖⁻¹ hx, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  · rw [smul_comm s, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le),
      inv_mul_lt_iff₀ hxpos, mul_comm]
    exact hsmall

end Kirchhoff.Weights
