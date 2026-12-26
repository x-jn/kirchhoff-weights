module

public import Weights.DomainForms

/-!
# Uniqueness of the Hilbert form space from a shifted inverse

For an injective continuous inclusion j, the range of j* is dense.
When j j* = k k*, the identity on the common dense core extends
isometrically to the full Hilbert domains.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.ClosedForm

open ContinuousLinearMap Filter Function Topology
open scoped RealInnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {j : F →L[ℝ] E} {k : G →L[ℝ] E}

theorem dense_adjoint (hj : Injective j) : DenseRange (adjoint j) := by
  have hz : (adjoint j).rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    apply hj
    rw [map_zero]
    apply ext_inner_right ℝ
    intro y
    rw [inner_zero_left, ← adjoint_inner_right]
    exact ((adjoint j).range.mem_orthogonal' x).mp hx _ ⟨y,rfl⟩
  change Dense ((adjoint j).range : Set F)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    hz, Submodule.bot_orthogonal_eq_top]

theorem adjoint_norm_eq (h : inverse j = inverse k) (x : E) :
    ‖adjoint j x‖ = ‖adjoint k x‖ := by
  have he : ‖adjoint j x‖ ^ 2 = ‖adjoint k x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      adjoint_inner_left,adjoint_inner_left]
    exact congrArg (fun T : E →L[ℝ] E => ⟪x,T x⟫) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem exists_lift (hj : Injective j) (h : inverse j = inverse k) (u : F) :
    ∃ v : G, k v = j u ∧ ‖v‖ = ‖u‖ := by
  obtain ⟨x,hx,hu⟩ := mem_closure_iff_seq_limit.mp (dense_adjoint hj u)
  choose a ha using hx
  have hl : Tendsto (fun n => adjoint j (a n)) atTop (𝓝 u) :=
    hu.congr' (Eventually.of_forall fun n => (ha n).symm)
  have hc : CauchySeq (fun n => adjoint k (a n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← adjoint_norm_eq h, map_sub, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (k.continuous.continuousAt.tendsto.comp hv)
      (j.continuous.continuousAt.tendsto.comp hl) (Eventually.of_forall fun n =>
        DFunLike.congr_fun h.symm (a n))
  · exact tendsto_nhds_unique_of_eventuallyEq hv.norm hl.norm
      (Eventually.of_forall fun n => (adjoint_norm_eq h (a n)).symm)

theorem exists_isometry (hj : Injective j) (hk : Injective k) (h : inverse j = inverse k) :
    ∃ T : F ≃ₗᵢ[ℝ] G, ∀ u, k (T u) = j u := by
  choose f hf he using exists_lift hj h
  let T : F →ₗᵢ[ℝ] G := {
    toFun := f
    map_add' := fun x y => hk (by rw [map_add, hf, hf, hf, map_add])
    map_smul' := fun c x => hk (by rw [RingHom.id_apply, map_smul, hf, hf, map_smul])
    norm_map' := he }
  have hs : Surjective T := by
    intro y
    obtain ⟨x,hx,_⟩ := exists_lift hk h.symm y
    exact ⟨x,hk ((hf x).trans hx)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective T hs,hf⟩

end Kirchhoff.Weights.ClosedForm
