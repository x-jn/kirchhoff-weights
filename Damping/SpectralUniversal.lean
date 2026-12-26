module

public import Damping.SpectralIndependent
public import Damping.UniquenessEvolution

@[expose] public section

/-!
# One trajectory and one terminal time in every spectral model

The obstruction applies to all graph-class extensions, including
ones with a different spectral measure space or representatives of the
data. No assertion is made here about weaker continuations.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter Damping.SpectralTail

variable {H Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z}
  {ω : Y → ℝ} {ξ : Z → ℝ} {γ : ℝ → ℝ} {T : ℝ}
  {P Q : ℝ → H} {A : H →ₗ.[ℝ] H}
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {V : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- A Borel multiplier specified only on the frequency half-line. -/
theorem Represents.multiplies_iff_Ici (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) {p q : H} :
    Multiplies U (γ ∘ ω) p q ↔ Multiplies V (γ ∘ ξ) p q := by
  let γ' (r : ℝ) := γ (max 0 r)
  let f (r : ℝ) : Ici (0 : ℝ) := ⟨max 0 r,mem_Ici.mpr (le_max_left _ _)⟩
  have hf : Measurable f := Measurable.subtype_mk (measurable_const.max measurable_id)
  have hγ' : Measurable γ' := hγ.comp hf
  have hu : γ' ∘ ω = γ ∘ ω := funext fun y => congrArg γ (max_eq_right (hU.2.1 y))
  have hv : γ' ∘ ξ = γ ∘ ξ := funext fun y => congrArg γ (max_eq_right (hV.2.1 y))
  rw [← hu,← hv]
  exact hU.multiplies_iff hV hA hnn hγ'

theorem SmoothEvolution.terminal_in_model (hs : SmoothEvolution A U ω (γ ∘ ω) T P Q)
    (hb : OperatorBlowup U ω T P Q) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (hγ : RegularDamping γ) :
    SmoothEvolution A V ξ (γ ∘ ξ) T P Q ∧
    OperatorBlowup V ξ T P Q ∧
    (∀ J : Set ℝ, J.OrdConnected → ∀ R S,
      Evolution V ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S →
        ∀ t ∈ Ico 0 T ∩ J, P t = R t ∧ Q t = S t) ∧
    (∀ J : Set ℝ, J.OrdConnected → T ∈ J →
      ¬ ∃ R S, Evolution V ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S) ∧
    ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f g : Z → ℝ,
      ⇑(V (P 0)) =ᵐ[μ] f → ⇑(V (Q 0)) =ᵐ[μ] g →
      ¬ ∃ u v, Local.IsSolution μ ξ (γ ∘ ξ) (fun s => 1+s) J 0 f g u v := by
  have hm : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun a b hab => hγ.1 a.property b.property hab
  have hno (J : Set ℝ) (hJ : J.OrdConnected) (hT : T ∈ J) :=
    hb.no_evolution hs.solution hs.representation hV hA hnn hm.measurable hγ.2.1
      Powers.string_law hJ hT
  refine ⟨hs.change_model hV hA hnn hm.measurable hγ.2.1,
    hb.change_model hs.representation hV hA hnn,?_,hno,?_⟩
  · intro J hJ R S hRS t ht
    exact hs.solution.independent hRS hs.representation hV hA hnn hm.measurable hγ.2.1
      Powers.string_law ordConnected_Ico hJ ht.1 ht.2 ht.1.1
  · rintro J hJ hT f g hf hg ⟨u,v,huv⟩
    obtain ⟨R,S,hRS,_⟩ := hV.lift (p := P 0) (q := Q 0)
      (huv.change_initial hf.symm hg.symm) hJ
    exact hno J hJ hT ⟨R,S,hRS⟩

end Damping.Spectral
