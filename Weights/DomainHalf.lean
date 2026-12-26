module

public import Weights.DomainHalfGraph
public import Weights.DomainHalfEmbedding

@[expose] public section

/-!
# The square-root domain of a nonnegative form operator

No spectral gap is needed. In particular the kernel of a Neumann
realization is retained by the use of the full graph norm.
-/

noncomputable section

namespace Kirchhoff.Weights.ClosedForm

open Function Filter Set Topology
open scoped RealInnerProductSpace ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {j : F →L[ℝ] E} {hA : IsSelfAdjoint (operator j)} {hn : OperatorNonnegative (operator j)}

/-- Identity in the ambient Hilbert space identifies the full form
norm isometrically with the Hilbert graph norm. -/
theorem half_isometry (hj : Injective j) (hd : DenseRange j)
    (hA : IsSelfAdjoint (operator j)) (hn : OperatorNonnegative (operator j)) :
    ∃ T : F ≃ₗᵢ[ℝ] HalfSpace hA hn, ∀ u, (T u).val.fst = j u := by
  apply exists_isometry hj (inclusionHalf_injective hA hn)
  rw [shifted_inverse_half]
  ext y
  have h := (mem_graph_iff hd _ _).mp ((shiftedInverse_spec hA hn).right y)
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_add_cancel] at h

theorem has_half (hj : Injective j) (hd : DenseRange j)
    (hA : IsSelfAdjoint (operator j)) (hn : OperatorNonnegative (operator j)) (u : F) :
    ∃ y : E, HasSpectralPower hA hn (1/2) (j u) y ∧
      ‖u‖ ^ 2 = ‖j u‖ ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨T,hT⟩ := half_isometry hj hd hA hn
  refine ⟨(T u).val.snd,?_,?_⟩
  · rw [← hT]
    exact half_graph hA hn (T u)
  · have h := powerGraph_norm_sq (hA := hA) (hn := hn)
      (show (0:ℝ) ≤ 1/2 by norm_num) (T u)
    rwa [T.norm_map,hT] at h

theorem half_domain (hj : Injective j) (hd : DenseRange j)
    (hA : IsSelfAdjoint (operator j)) (hn : OperatorNonnegative (operator j)) (x : E) :
    (∃ y : E, HasSpectralPower hA hn (1/2) x y) ↔ x ∈ Set.range j := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨T,hT⟩ := half_isometry hj hd hA hn
    let w : HalfSpace hA hn := ⟨WithLp.toLp 2 (x,y),
      (mem_powerGraph (hA := hA) (hn := hn) (show (0:ℝ) ≤ 1/2 by norm_num) _).mpr hy⟩
    refine ⟨T.symm w,?_⟩
    rw [← hT, T.apply_symm_apply]
    rfl
  · rintro ⟨u,rfl⟩
    obtain ⟨y,hy,_⟩ := has_half hj hd hA hn u
    exact ⟨y,hy⟩

theorem no_form_trace (hj : Injective j) (hd : DenseRange j)
    {γ φ : ℝ → ℝ} {ε T : ℝ} {P Q D : ℝ → E}
    (h : IntrinsicOutcome hA hn γ φ ε T P Q D) :
    ∃ u : ℝ → F, ContDiffOn ℝ ∞ u (Ico 0 T) ∧ EqOn (j ∘ u) P (Ico 0 T) ∧
      ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v)) := by
  obtain ⟨L,hL⟩ := half_isometry hj hd hA hn
  obtain ⟨X,hX,hP,hno⟩ := h.no_energy_trace
  refine ⟨L.symm ∘ X,L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn.comp
    hX (mapsTo_univ _ _),?_,?_⟩
  · intro t ht
    simp only [Function.comp_apply, ← hL, L.apply_symm_apply]
    exact hP ht
  intro x v ht
  apply hno (L x) v
  have hl : Tendsto (L ∘ (L.symm ∘ X)) (𝓝[<] T) (𝓝 (L x)) :=
    (L.continuous.tendsto x).comp ht.fst_nhds
  have hl' : Tendsto X (𝓝[<] T) (𝓝 (L x)) := by
    simpa only [Function.comp_def, L.apply_symm_apply] using hl
  exact hl'.prodMk_nhds ht.snd_nhds

end Kirchhoff.Weights.ClosedForm
