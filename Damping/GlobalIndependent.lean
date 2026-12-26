module

public import Damping.GlobalTransport
public import Damping.CyclicUniqueness
public import Damping.Uniqueness

@[expose] public section

/-!
# Independence of the spectral solution

Two spectral descriptions of the same nonnegative self-adjoint
operator give the same physical curves for the same Hilbert data.
The assertion compares arbitrary solution intervals.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 μ}
    {ω : Y → ℝ} {ξ : Z → ℝ} {A : H →ₗ.[𝕜] H} {p q : H}
    {P Q R S : ℝ → H} {m γ : ℝ → ℝ} {J K : Set ℝ} [CompleteSpace H]

/-- The graph of an arbitrary real Borel multiplier is intrinsic. -/
theorem Represents.multiplies_iff (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) {f : ℝ → ℝ} (hf : Measurable f) :
    Multiplies U (f ∘ ω) p q ↔ Multiplies V (f ∘ ξ) p q := by
  have h : SameMeasures U ω V ξ := hU.scalarMeasure_eq hV hA hnn
  exact h.multiplies_iff hU.1 hV.1 hf

/-- Physical uniqueness on the common forward part, across different
spectral models, including models with different universes of points. -/
theorem Evolution.independent (hs : Evolution U ω (γ ∘ ω) m J p q P Q)
    (hs' : Evolution V ξ (γ ∘ ξ) m K p q R S)
    (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (hg : ∀ r ≥ 0, 0 ≤ γ r)
    (hm : KirchhoffLaw m) (hJ : J.OrdConnected) (hK : K.OrdConnected)
    {t : ℝ} (ht : t ∈ J) (ht' : t ∈ K) (h0 : 0 ≤ t) :
    P t = R t ∧ Q t = S t := by
  let γ' (r : ℝ) := γ (max 0 r)
  let f (r : ℝ) : Ici (0 : ℝ) := ⟨max 0 r, mem_Ici.mpr (le_max_left _ _)⟩
  have hf : Measurable f := Measurable.subtype_mk (measurable_const.max measurable_id)
  have hγ' : Measurable γ' := hγ.comp hf
  have hu : γ' ∘ ω = γ ∘ ω :=
    funext fun y => congrArg γ (max_eq_right (hU.2.1 y))
  have hv : γ' ∘ ξ = γ ∘ ξ :=
    funext fun y => congrArg γ (max_eq_right (hV.2.1 y))
  have h : SameMeasures U ω V ξ := hU.scalarMeasure_eq hV hA hnn
  rw [← hu] at hs
  have h₁ := h.evolution_window hU hV hγ' hm.1.continuousOn hs hJ ht h0
  rw [hv] at h₁
  obtain ⟨u,v,hs₁,hPQ⟩ := h₁.modal
  obtain ⟨w,z,hs₂,hRS⟩ := hs'.modal
  obtain ⟨hlip,b,hb,hbm⟩ := hm
  have he := hs₁.unique hs₂ hV.1 hV.2.1 (fun y => hg _ (hV.2.1 y))
    hlip hb hbm ordConnected_Icc hK
  have ht₀ := right_mem_Icc.mpr h0
  obtain ⟨hP,hQ⟩ := hPQ t ht₀
  obtain ⟨hR,hS⟩ := hRS t ht'
  refine ⟨V.injective (Lp.ext ?_), V.injective (Lp.ext ?_)⟩
  · filter_upwards [hP,hR,he] with y hP' hR' he'
    exact hP'.trans ((he' t ⟨ht₀,ht'⟩ h0).1.trans hR'.symm)
  · filter_upwards [hQ,hS,he] with y hQ' hS' he'
    exact hQ'.trans ((he' t ⟨ht₀,ht'⟩ h0).2.trans hS'.symm)

end Damping.Spectral
