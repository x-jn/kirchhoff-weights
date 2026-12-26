module

public import Damping.GlobalIndependent
public import Damping.GlobalGraph
public import Damping.DichotomyIntrinsicData

@[expose] public section

/-!
# Global uniqueness in a second coordinate system
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ}
    {ω : Y → ℝ} {ξ : Z → ℝ} {A : H →ₗ.[𝕜] H} {p q : H}
    {P Q R S : ℝ → H} {m γ : ℝ → ℝ} [CompleteSpace H]

theorem Evolution.compare_global (hs : Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q)
    (hs' : Evolution V ξ (γ ∘ ξ) m (Ici 0) p q R S)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : KirchhoffLaw m) :
    UniqueEvolution V ξ (γ ∘ ξ) m p q P Q ∧
      ∀ t ≥ 0, P t = R t ∧ Q t = S t := by
  have hu : ∀ J : Set ℝ, J.OrdConnected → ∀ F G,
      Evolution V ξ (γ ∘ ξ) m J p q F G →
      ∀ t ∈ J, 0 ≤ t → P t = F t ∧ Q t = G t := by
    intro J hJ F G hFG t ht ht0
    exact hs.independent hFG hU hV hA hnn hγ hg hm ordConnected_Ici hJ ht0 ht ht0
  have he (t : ℝ) (ht : 0 ≤ t) : P t = R t ∧ Q t = S t :=
    hu _ ordConnected_Ici R S hs' t ht ht
  exact ⟨⟨hs'.congr_on (fun t ht => (he t ht).1) (fun t ht => (he t ht).2), hu⟩, he⟩

/-- Once the modal equations are known in another representation, the
same intrinsic graph curves still certify continuity there. -/
theorem Evolution.of_modalEstimate (hs : Evolution U ω (γ ∘ ω) m (Ici 0) p q P Q)
    (hd : ModalEstimate V ξ (γ ∘ ξ) m p q P Q)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) :
    Evolution V ξ (γ ∘ ξ) m (Ici 0) p q P Q := by
  obtain ⟨u,v,hsol,hcoord,_⟩ := hd
  obtain ⟨X,D,hX,hD,hXD⟩ := hs.graphs
  refine ⟨hs.initial,hs.cont,hs.derivative,⟨X,D,hX,hD,?_⟩,⟨u,v,hsol,hcoord⟩⟩
  intro t ht
  exact ⟨(hU.multiplies_iff hV hA hnn (measurable_id.pow_const (2 * (3/4 : ℝ)))).mp
      (hXD t ht).1,
    (hU.multiplies_iff hV hA hnn (measurable_id.pow_const (2 * (1/4 : ℝ)))).mp
      (hXD t ht).2⟩

end Damping.Spectral
