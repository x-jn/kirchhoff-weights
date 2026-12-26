module

public import Weights.BoundaryRegularModelIntrinsic

@[expose] public section

/-!
# Full terminal limits and the graph topology

Every choice of values of the powers on the half-open interval gives
the same left limit. In particular the no-trace assertion holds for the
triple (P,A^(1/2)P,Q) in the product Hilbert topology.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {T σ ε : ℝ} {P Q D X V : ℝ → E} {γ φ : ℝ → ℝ}

theorem SpectralDivergence.no_graph_trace (h : SpectralDivergence hA hn T P Q)
    (hT : 0 < T) (hX : ∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2) (P t) (X t))
    (x y v : E) :
    ¬ Tendsto (fun t => ((P t,X t),Q t)) (𝓝[<] T) (𝓝 ((x,y),v)) := by
  intro ht
  obtain ⟨Y,hY,hl⟩ := h.1
  have he : X =ᶠ[𝓝[<] T] Y := by
    filter_upwards [Ico_mem_nhdsLT hT] with t h'
    exact (hX t h').unique (hY t h')
  exact hl y v ⟨ht.fst_nhds.snd_nhds.congr' he,ht.snd_nhds⟩

theorem SpectralDivergence.full_left_limit (h : SpectralDivergence hA hn T P Q)
    (hT : 0 < T) (hσ : 0 < σ)
    (hX : ∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2+σ) (P t) (X t))
    (hV : ∀ t ∈ Ico 0 T, HasSpectralPower hA hn σ (Q t) (V t)) :
    Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop := by
  obtain ⟨Y,Z,he,ht⟩ := h.2 σ hσ
  refine ht.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t h'
  rw [((he t h').1).unique (hX t h'),((he t h').2).unique (hV t h')]

theorem IntrinsicOutcome.no_graph_trace (h : IntrinsicOutcome hA hn γ φ ε T P Q D) :
    ∃ X : ℝ → E, ContDiffOn ℝ ∞ X (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2) (P t) (X t)) ∧
      ∀ x y v, ¬ Tendsto (fun t => ((P t,X t),Q t)) (𝓝[<] T) (𝓝 ((x,y),v)) := by
  obtain ⟨hT,_,_,_,hp,_,_,_,_,_,hb⟩ := h
  obtain ⟨X,hs,hX⟩ := hp.2 (1/2) (by norm_num)
  exact ⟨X,hs,hX,hb.no_graph_trace hT hX⟩

theorem IntrinsicOutcome.full_left_limit (h : IntrinsicOutcome hA hn γ φ ε T P Q D)
    (hσ : 0 < σ) :
    ∃ X V : ℝ → E, ContDiffOn ℝ ∞ X (Ico 0 T) ∧ ContDiffOn ℝ ∞ V (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2+σ) (P t) (X t) ∧
        HasSpectralPower hA hn σ (Q t) (V t)) ∧
      Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop := by
  obtain ⟨hT,_,_,_,hp,hq,_,_,_,_,hb⟩ := h
  obtain ⟨X,hs,hX⟩ := hp.2 (1/2+σ) (by positivity)
  obtain ⟨V,hr,hV⟩ := hq.2 σ hσ.le
  exact ⟨X,V,hs,hr,fun t ht => ⟨hX t ht,hV t ht⟩,hb.full_left_limit hT hσ hX hV⟩

end Kirchhoff.Weights
