module

public import Damping.SpectralLoss
public import Damping.SpectralUniversal

@[expose] public section

/-!
# Model-independent terminal behaviour and damping budget

The same two physical trajectories, the same terminal time and the
same damping vector work in every representation. Both the spatial
integrability at each time and the full time budget are retained.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter Damping.SpectralTail
open scoped InnerProductSpace ContDiff

universe v

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → ℝ} {γ : ℝ → ℝ} {T δ : ℝ}
  {P Q : ℝ → H} {A : H →ₗ.[ℝ] H} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν}

theorem SmoothEvolution.universal_loss (hs : SmoothEvolution A U ρ (γ ∘ ρ) T P Q)
    (hb : OperatorBlowup U ρ T P Q)
    (hA : IsSelfAdjoint A) (hnn : Nonnegative A) (hγ : RegularDamping γ)
    (hD : ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, Multiplies U (γ ∘ ρ) (Q t) (D t)) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ δ) :
    ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ δ ∧
    ∀ (Z : Type v) [MeasurableSpace Z] (μ : Measure Z)
      (V : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (ξ : Z → ℝ), Represents A V ξ →
    (∀ t ∈ Ico 0 T, Multiplies V (γ ∘ ξ) (Q t) (D t) ∧
      Integrable (fun y => γ (ξ y) * ‖V (Q t) y‖ ^ 2) μ ∧
      (∫ y, γ (ξ y) * ‖V (Q t) y‖ ^ 2 ∂μ) = ⟪D t,Q t⟫_ℝ) ∧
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
  obtain ⟨D,hd,hg,hi,hl⟩ := hD
  refine ⟨D,hd,hi,hl,?_⟩
  intro Z inst μ V ξ hV
  refine ⟨?_,hs.terminal_in_model hb hV hA hnn hγ⟩
  intro t ht
  have hm : Monotone (fun r : Ici (0 : ℝ) => γ r) :=
    fun a b hab => hγ.1 a.property b.property hab
  have hv := (hs.representation.multiplies_iff_Ici hV hA hnn hm.measurable).mp (hg t ht)
  exact ⟨hv,hv.rate EventuallyEq.rfl⟩

end Damping.Spectral
