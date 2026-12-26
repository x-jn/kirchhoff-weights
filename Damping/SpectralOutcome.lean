module

public import Damping.SpectralUniversalLoss
public import Damping.CyclicIntrinsic

@[expose] public section

/-!
# The operator conclusion and a concrete representation of it

The two curves and the damping vector precede every representation.
The canonical model is then exhibited on a disjoint sum indexed by a
subset of the original Hilbert space.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Filter Damping.SpectralTail
open scoped InnerProductSpace ContDiff Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {ε η : ℝ}

/-- The strong operator example with a finite prescribed loss bound. -/
def OperatorExample (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (γ φ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ P Q : ℝ → H,
    (∀ᵐ x ∂intrinsicMeasure hA hn (P 0), 1 ≤ x) ∧
    (∀ᵐ x ∂intrinsicMeasure hA hn (Q 0), 1 ≤ x) ∧
    (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hA hn (P 0) + intrinsicMeasure hA hn (Q 0))) < ⊤) ∧
    ∃ D : ℝ → H, ContDiffOn ℝ ∞ D (Ico 0 T) ∧
      IntegrableOn (fun t => ⟪D t,Q t⟫_ℝ) (Ico 0 T) ∧
      4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫_ℝ) ≤ ε ∧
    ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A U ξ →
    (∀ t ∈ Ico 0 T, Multiplies U (γ ∘ ξ) (Q t) (D t) ∧
      Integrable (fun y => γ (ξ y) * ‖U (Q t) y‖ ^ 2) ν ∧
      (∫ y, γ (ξ y) * ‖U (Q t) y‖ ^ 2 ∂ν) = ⟪D t,Q t⟫_ℝ) ∧
    SmoothEvolution A U ξ (γ ∘ ξ) T P Q ∧
    OperatorBlowup U ξ T P Q ∧
    (∀ J : Set ℝ, J.OrdConnected → ∀ R S,
      Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S →
        ∀ t ∈ Ico 0 T ∩ J, P t = R t ∧ Q t = S t) ∧
    (∀ J : Set ℝ, J.OrdConnected → T ∈ J →
      ¬ ∃ R S, Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S) ∧
    ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f g : Y → ℝ,
      ⇑(U (P 0)) =ᵐ[ν] f → ⇑(U (Q 0)) =ᵐ[ν] g →
      ¬ ∃ u v, Local.IsSolution ν ξ (γ ∘ ξ) (fun s => 1+s) J 0 f g u v

variable {hA : IsSelfAdjoint A} {hn : Nonnegative A}

theorem OperatorExample.mono (h : OperatorExample hA hn γ φ ε)
    (hε : ε ≤ η) : OperatorExample hA hn γ φ η := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,hl,hsol⟩ := h
  exact ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,hl.trans hε,hsol⟩

/-- In particular the set of models is nonempty. The physical
divergence is a full left limit and the energy variables have no
joint strong left trace. -/
theorem OperatorExample.concrete (h : OperatorExample hA hn γ φ ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ P Q : ℝ → H,
    (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(intrinsicMeasure hA hn (P 0) + intrinsicMeasure hA hn (Q 0))) < ⊤) ∧
    ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ),
        Represents A U (grid s) ∧ SmoothEvolution A U (grid s) (γ ∘ grid s) T P Q ∧
        (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies U (grid s) (P t) (X t)) ∧
          ∀ x v, ¬ (Tendsto X (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))) ∧
        ∀ b : ℝ, 0 < b → ∃ X V : ℝ → H,
          (∀ t ∈ Ico 0 T, Multiplies U (fun y => grid s y ^ (2 * (1/2 + b))) (P t) (X t) ∧
            Multiplies U (fun y => grid s y ^ (2*b)) (Q t) (V t)) ∧
          Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop := by
  obtain ⟨T,hT,P,Q,_,_,hd,_,_,_,_,hsol⟩ := h
  obtain ⟨s,μ,hμ,U,hU⟩ := representation_grid hA hn
  obtain ⟨_,hs,hb,_⟩ := hsol _ _ U _ hU
  exact ⟨T,hT,P,Q,hd,s,μ,hμ,U,hU,hs,hb.2⟩

end Damping.Spectral
