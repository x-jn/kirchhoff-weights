module

public import Weights.DomainPowerModel
public import Weights.BoundaryRegularModel
public import Damping.SpectralOutcome
public import Damping.CyclicProjection

@[expose] public section

/-!
# The operator outcome in intrinsic real spectral coordinates

The projection, measures, powers and damping image here are defined from
the original operator. A single model is used to prove all identities for
the same curves. Neither an eigenbasis nor a strictly positive lower
spectral bound on the whole space is assumed.
-/

noncomputable section

namespace Kirchhoff.Weights

open Set MeasureTheory Filter Damping
open scoped Topology RealInnerProductSpace ContDiff ENNReal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Y] {ν : Measure Y} {A : E →ₗ.[ℝ] E}
  {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ} {γ φ : ℝ → ℝ} {T ε : ℝ}
  {P Q : ℝ → E} {J : Set ℝ}

/-- A Borel symbol on the nonnegative half-line suffices. -/
theorem hasFrequencyValue_iff_nonnegative_model (hA : IsSelfAdjoint A)
    (hn : OperatorNonnegative A) (hU : Spectral.Represents A U ξ)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r)) (x z : E) :
    HasFrequencyValue hA hn γ x z ↔ Spectral.Multiplies U (γ ∘ ξ) x z := by
  let γ' (r : ℝ) := γ (max 0 r)
  let f (r : ℝ) : Ici (0 : ℝ) := ⟨max 0 r,mem_Ici.mpr (le_max_left _ _)⟩
  have hf : Measurable f := Measurable.subtype_mk (measurable_const.max measurable_id)
  have hγ' : Measurable γ' := hγ.comp hf
  have hu : γ' ∘ ξ = γ ∘ ξ := funext fun y => congrArg γ (max_eq_right (hU.2.1 y))
  have hr : γ' ∘ resolventFrequency = γ ∘ resolventFrequency :=
    funext fun t => congrArg γ (max_eq_right (resolventFrequency_nonneg t))
  rw [← hu,HasFrequencyValue,← hr]
  exact hasFrequencyValue_iff_model hA hn hU hγ' x z

/-- A common smooth curve in every real graph domain. -/
def SmoothSpectralCurve (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (J : Set ℝ) (P : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ P J ∧ ∀ q : ℝ, 0 ≤ q → ∃ X : ℝ → E,
    ContDiffOn ℝ ∞ X J ∧ ∀ t ∈ J, HasSpectralPower hA hn q (P t) (X t)

theorem smoothSpectralCurve_of_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ξ) (hp : Spectral.SmoothPowers U ξ J P) :
    SmoothSpectralCurve hA hn J P := by
  refine ⟨hp.1,fun q hq => ?_⟩
  obtain ⟨X,hs,hX⟩ := hp.2 q hq
  exact ⟨X,hs,fun t ht => (hasSpectralPower_iff_model hA hn hU _ _ _).mpr (hX t ht)⟩

/-- Full left divergence in every higher norm and absence of a joint
limit even for the homogeneous energy pair. -/
def SpectralDivergence (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (T : ℝ) (P Q : ℝ → E) : Prop :=
  (∃ X : ℝ → E, (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2) (P t) (X t)) ∧
    ∀ x v, ¬ (Tendsto X (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))) ∧
  ∀ σ : ℝ, 0 < σ → ∃ X V : ℝ → E,
    (∀ t ∈ Ico 0 T, HasSpectralPower hA hn (1/2+σ) (P t) (X t) ∧
      HasSpectralPower hA hn σ (Q t) (V t)) ∧
    Tendsto (fun t => ‖X t‖^2 + ‖V t‖^2) (𝓝[<] T) atTop

theorem spectralDivergence_of_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ξ) (hb : SpectralTail.OperatorBlowup U ξ T P Q) :
    SpectralDivergence hA hn T P Q := by
  obtain ⟨_,⟨X,hX,hl⟩,h⟩ := hb
  refine ⟨⟨X,?_,hl⟩,?_⟩
  · intro t ht
    rw [hasSpectralPower_iff_model hA hn hU]
    simpa only [show (2 : ℝ) * (1/2) = 1 by norm_num,Real.rpow_one] using hX t ht
  · intro σ hσ
    obtain ⟨Y,V,hY,hV⟩ := h σ hσ
    exact ⟨Y,V,fun t ht =>
      ⟨(hasSpectralPower_iff_model hA hn hU _ _ _).mpr (hY t ht).1,
       (hasSpectralPower_iff_model hA hn hU _ _ _).mpr (hY t ht).2⟩,hV⟩

/-- Spectral data and terminal behavior on the original Hilbert space. -/
def IntrinsicOutcome (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (γ φ : ℝ → ℝ) (ε T : ℝ) (P Q D : ℝ → E) : Prop :=
  0 < T ∧
  frequencyProjection hA hn (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici) (P 0) = P 0 ∧
  frequencyProjection hA hn (show MeasurableSet (Ici (1 : ℝ)) from measurableSet_Ici) (Q 0) = Q 0 ∧
  (∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
    (∫⁻ r, ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q)
      ∂(frequencyMeasure hA hn (P 0) + frequencyMeasure hA hn (Q 0))) < ⊤) ∧
  SmoothSpectralCurve hA hn (Ico 0 T) P ∧ SmoothSpectralCurve hA hn (Ico 0 T) Q ∧
  ContDiffOn ℝ ∞ D (Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, HasFrequencyValue hA hn γ (Q t) (D t)) ∧
  IntegrableOn (fun t => ⟪D t,Q t⟫) (Ico 0 T) ∧
  4 * (∫ t in Ico 0 T, ⟪D t,Q t⟫) ≤ ε ∧
  SpectralDivergence hA hn T P Q

/-- Extract the original graph-equation tower and the intrinsic terminal
information simultaneously. Choosing the same canonical representation as
in `OperatorExample.concrete` retains the given damping image and both
high-frequency projections. -/
theorem intrinsic_outcome (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hγ : Measurable (fun r : Ici (0 : ℝ) => γ r))
    (h : Spectral.OperatorExample hA (Spectral.nonnegative_iff.mpr hn) γ φ ε) :
    ∃ (T : ℝ) (P Q D : ℝ → E), IntrinsicOutcome hA hn γ φ ε T P Q D ∧
      ∃ (X : ℕ → ℝ → E) (Z : ℝ → E), X 0 = P ∧
        (∀ k, ∀ t ∈ Ico 0 T, (X k t,X (k+1) t) ∈ A.graph) ∧
        (∀ k, ContDiffOn ℝ ∞ (X k) (Ico 0 T)) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt (X 0) (Q t) (Ico 0 T) t) ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
        ∀ t ∈ Ico 0 T, Z t + (2 : ℝ) • D t + (1 + ⟪X 1 t,X 0 t⟫) • X 1 t = 0 := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,hl,hsol⟩ := h
  have hn' := Spectral.nonnegative_iff.mpr hn
  obtain ⟨s,μ,_,U,hU⟩ := Spectral.representation_grid hA hn'
  obtain ⟨hm,he,hb,_⟩ := hsol _ _ U _ hU
  have hmul (t : ℝ) (ht : t ∈ Ico 0 T) := (hm t ht).1
  refine ⟨T,P,Q,D,?_,he.physical_graph hmul⟩
  refine ⟨hT,?_,?_,?_,smoothSpectralCurve_of_model hA hn hU he.powers.1,
    smoothSpectralCurve_of_model hA hn hU he.powers.2,hD,?_,hi,hl,
    spectralDivergence_of_model hA hn hU hb⟩
  · rw [frequencyProjection_eq_model hA hn hU]
    exact (hU.clusterFixed_iff hA hn' (measurableSet_Ici (a := (1 : ℝ))) _).mpr hp
  · rw [frequencyProjection_eq_model hA hn hU]
    exact (hU.clusterFixed_iff hA hn' (measurableSet_Ici (a := (1 : ℝ))) _).mpr hq
  · have hmeasure (x : E) : frequencyMeasure hA hn x = Spectral.intrinsicMeasure hA hn' x :=
      (frequencyMeasure_eq_model hA hn hU x).trans (hU.intrinsicMeasure_eq hA hn' x).symm
    rw [hmeasure,hmeasure]
    exact hd
  · exact fun t ht => (hasFrequencyValue_iff_nonnegative_model hA hn hU hγ _ _).mpr (hmul t ht)

end Kirchhoff.Weights
