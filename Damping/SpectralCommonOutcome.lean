module

public import Damping.SpectralPhysicalEnergy
public import Damping.SpectralSupportExact
public import Damping.UniquenessLimits
public import Damping.TerminalFamilyGraph
public import Weights.BoundaryRegularModelIntrinsic

@[expose] public section

/-!
# A single operator trajectory before choosing the spectral coordinates

The intrinsic data, full support, powers, terminal behaviour and loss
all concern the same curves. A concrete model is included as a witness.
Additional models can have frequency spaces in any universe.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter
open Damping.SpectralTail (OperatorBlowup)
open Kirchhoff.Weights
open scoped InnerProductSpace ContDiff Topology

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε : ℝ} {P Q L D : ℝ → H}

structure CommonOutcome (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (γ φ : ℝ → ℝ) (ε T : ℝ) (P Q L D : ℝ → H) : Prop where
  intrinsic : IntrinsicOutcome hA (nonnegative_iff.mp hn) γ φ ε T P Q D
  smooth : ContDiffOn ℝ ∞ L (Ico 0 T)
  strain : ∀ t ∈ Ico 0 T, HasSpectralPower hA (nonnegative_iff.mp hn) (1/2) (P t) (L t)
  balance : PhysicalBalance L Q D T ε
  noTrace : ∀ x v, ¬ (Tendsto L (𝓝[<] T) (𝓝 x) ∧ Tendsto Q (𝓝[<] T) (𝓝 v))
  model : ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
    ∃ U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ),
      SmoothEvolution A U (grid s) (γ ∘ grid s) T P Q ∧ OperatorBlowup U (grid s) T P Q

theorem OperatorExample.common (h : OperatorExample hA hn γ φ ε) (hγ : RegularDamping γ) :
    ∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,hl,hsol⟩ := h
  obtain ⟨s,μ,hμ,U,hU⟩ := representation_grid hA hn
  obtain ⟨hm,he,hb,_⟩ := hsol _ _ U _ hU
  obtain ⟨L,hL,hx,_⟩ := he.equations
  have hdamp (t : ℝ) (ht : t ∈ Ico 0 T) := (hm t ht).1
  have hn' := nonnegative_iff.mp hn
  refine ⟨T,P,Q,L,D,?_,hL,?_,he.physical_balance hγ hx hdamp hi hl,?_,
    s,μ,hμ,U,he,hb⟩
  · refine ⟨hT,?_,?_,?_,smoothSpectralCurve_of_model hA hn' hU he.powers.1,
      smoothSpectralCurve_of_model hA hn' hU he.powers.2,hD,?_,hi,hl,
      spectralDivergence_of_model hA hn' hU hb⟩
    · rw [frequencyProjection_eq_model hA hn' hU]
      exact (hU.clusterFixed_iff hA hn (measurableSet_Ici (a := (1:ℝ))) _).mpr hp
    · rw [frequencyProjection_eq_model hA hn' hU]
      exact (hU.clusterFixed_iff hA hn (measurableSet_Ici (a := (1:ℝ))) _).mpr hq
    · have ht (x : H) : frequencyMeasure hA hn' x = intrinsicMeasure hA hn x :=
        (frequencyMeasure_eq_model hA hn' hU x).trans (hU.intrinsicMeasure_eq hA hn x).symm
      rw [ht,ht]
      exact hd
    have hmon : Monotone (fun t : Ici (0:ℝ) => γ t) :=
      fun a b hv => hγ.1 a.property b.property hv
    exact fun t ht =>
      (hasFrequencyValue_iff_nonnegative_model hA hn' hU hmon.measurable _ _).mpr (hdamp t ht)
  · intro t ht
    rw [hasSpectralPower_iff_model hA hn' hU]
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num, Real.rpow_one] using hx t ht
  intro x v
  have hno := hb.no_limit hx x v
  rw [hb.lifespan.2.2] at hno
  exact hno

namespace CommonOutcome

variable (h : CommonOutcome hA hn γ φ ε T P Q L D)

include h

theorem support_iff {B : Set ℝ} (hB : MeasurableSet B) {t : ℝ} (ht : t ∈ Ico 0 T) :
    let π := frequencyProjection hA (nonnegative_iff.mp hn) hB
    (π (P t) = P t ∧ π (Q t) = Q t) ↔ (π (P 0) = P 0 ∧ π (Q 0) = Q 0) := by
  obtain ⟨_,_,_,_,he,_⟩ := h.model
  dsimp only
  rw [frequencyProjection_eq_model hA (nonnegative_iff.mp hn) he.representation]
  exact he.solution.projection_fixed_iff he.representation hB ht

theorem high {t : ℝ} (ht : t ∈ Ico 0 T) :
    let π := frequencyProjection hA (nonnegative_iff.mp hn) (measurableSet_Ici (a := (1:ℝ)))
    π (P t) = P t ∧ π (Q t) = Q t :=
  (h.support_iff measurableSet_Ici ht).mpr ⟨h.intrinsic.2.1,h.intrinsic.2.2.1⟩

theorem data (Θ : ℝ) (hΘ : 0 < Θ) (q : ℝ) (hq : 0 < q) :
    let μ := frequencyMeasure hA (nonnegative_iff.mp hn) (P 0) +
      frequencyMeasure hA (nonnegative_iff.mp hn) (Q 0)
    (∫⁻ r in Ici (1:ℝ), ENNReal.ofReal (Real.exp (Θ * φ r) * r ^ q) ∂μ) < ⊤ := by
  intro μ
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
    (h.intrinsic.2.2.2.1 Θ hΘ q hq)

variable {Y : Type v} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ξ : Y → ℝ}

theorem multipliers (hU : Represents A U ξ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Multiplies U ξ (P t) (L t) ∧ Multiplies U (γ ∘ ξ) (Q t) (D t) := by
  obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := h.intrinsic
  refine ⟨?_, (hd t ht).multiplies hU⟩
  have hv := (hasSpectralPower_iff_model hA (nonnegative_iff.mp hn) hU _ _ _).mp (h.strain t ht)
  simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using hv

theorem in_model (hU : Represents A U ξ) (hγ : RegularDamping γ) :
    SmoothEvolution A U ξ (γ ∘ ξ) T P Q ∧
    OperatorBlowup U ξ T P Q ∧
    Local.IsGraphSolution ν ξ (γ ∘ ξ) (fun s => 1+s) (Ico 0 T) 0 (U (P 0)) (U (Q 0))
      (fun t => U (P t)) (fun t => U (Q t)) ∧
    (∀ t ∈ Ico 0 T, Multiplies U ξ (P t) (L t) ∧ Multiplies U (γ ∘ ξ) (Q t) (D t) ∧
      Integrable (fun y => γ (ξ y) * ‖U (Q t) y‖ ^ 2) ν ∧
      (∫ y, γ (ξ y) * ‖U (Q t) y‖ ^ 2 ∂ν) = ⟪D t,Q t⟫_ℝ) ∧
    (∀ J : Set ℝ, J.OrdConnected → ∀ R S,
      Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S →
        ∀ t ∈ Ico 0 T ∩ J, P t = R t ∧ Q t = S t) ∧
    (∀ J : Set ℝ, J.OrdConnected → T ∈ J →
      ¬ ∃ R S, Evolution U ξ (γ ∘ ξ) (fun s => 1+s) J (P 0) (Q 0) R S) ∧
    ∀ J : Set ℝ, J.OrdConnected → T ∈ J → ∀ f g : Y → ℝ,
      ⇑(U (P 0)) =ᵐ[ν] f → ⇑(U (Q 0)) =ᵐ[ν] g →
      ¬ ∃ u v, Local.IsSolution ν ξ (γ ∘ ξ) (fun s => 1+s) J 0 f g u v := by
  obtain ⟨_,_,_,_,he,hb⟩ := h.model
  obtain ⟨hs,hb',hu⟩ := he.terminal_in_model hb hU hA hn hγ
  refine ⟨hs,hb',hs.graph,?_,hu⟩
  intro t ht
  obtain ⟨hx,hd⟩ := h.multipliers hU ht
  exact ⟨hx,hd,hd.rate EventuallyEq.rfl⟩

end CommonOutcome

theorem CommonOutcome.conserved (h : CommonOutcome hA hn (fun _ => 0) φ ε T P Q L D)
    {t : ℝ} (ht : t ∈ Ico 0 T) : physicalEnergy L Q t = physicalEnergy L Q 0 := by
  obtain ⟨s,μ,_,U,he,_⟩ := h.model
  refine h.balance.conserved (fun r hr => ?_) ht
  apply U.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [(h.multipliers he.representation hr).2, Lp.coeFn_zero ℝ 2 (DirectSum.measure μ)] with y hy hz
  rw [hy,hz]
  simp

end Damping.Spectral
