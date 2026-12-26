module

public import Damping.SpectralCommonEquation
public import Damping.SpectralPacketPlans
public import Damping.SpectralThreshold

@[expose] public section

/-!
# Cost and support in the operator threshold

All the statements in the real Hilbert space pertain to one solution.
The direction forcing finiteness of the integral does not use any
packet construction or hypothesis on relative density.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter
open Kirchhoff.Weights Damping.Clusters Damping.Clusters.Certified

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε : ℝ} {P Q L D : ℝ → H}

theorem CommonOutcome.example (h : CommonOutcome hA hn γ φ ε T P Q L D)
    (hγ : RegularDamping γ) : OperatorExample hA hn γ φ ε := by
  obtain ⟨ht,hp,hq,hd,_,_,hD,_,hi,hl,_⟩ := h.intrinsic
  obtain ⟨_,_,_,_,he,_⟩ := h.model
  have hU := he.representation
  rw [frequencyProjection_eq_model hA (nonnegative_iff.mp hn) hU] at hp hq
  have hf (x : H) : frequencyMeasure hA (nonnegative_iff.mp hn) x = intrinsicMeasure hA hn x :=
    (frequencyMeasure_eq_model hA (nonnegative_iff.mp hn) hU x).trans
      (hU.intrinsicMeasure_eq hA hn x).symm
  rw [hf,hf] at hd
  refine ⟨T,ht,P,Q,(hU.clusterFixed_iff hA hn measurableSet_Ici _).mp hp,
    (hU.clusterFixed_iff hA hn measurableSet_Ici _).mp hq,hd,D,hD,hi,hl,?_⟩
  intro Y inst ν U ξ hu
  obtain ⟨hs,hb,_,hm,hu'⟩ := h.in_model hu hγ
  exact ⟨fun t ht => (hm t ht).2,hs,hb,hu'⟩

theorem operatorExample_iff_common (hγ : RegularDamping γ) :
    OperatorExample hA hn γ φ ε ↔
    ∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D :=
  ⟨fun h => h.common hγ, by rintro ⟨_,_,_,_,_,h⟩; exact h.example hγ⟩

theorem CommonOutcome.criterion_lt_top (h : CommonOutcome hA hn γ φ ε T P Q L D)
    (hγ : RegularDamping γ) (hφ : Weight φ) : Waits.criterion γ φ < ⊤ :=
  (h.example hγ).criterion_lt_top hγ hφ

theorem criterion_iff_common_of_plans (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ)
    (h : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ξ : Y → ℝ), Represents A U ξ →
      ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
        Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
        PacketPlans U (fun y => b * ξ y) (Dilation.drag b γ) (Dilation.test b φ)) :
    Waits.criterion γ φ < ⊤ ↔ ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∃ P Q L D : ℝ → H, CommonOutcome hA hn γ φ ε T P Q L D := by
  constructor
  · exact fun hf ε hε => (operator_of_plans hA hn hrel hγ hφ hf h ε hε).common hγ
  intro he
  obtain ⟨_,_,_,_,_,hw⟩ := he 1 one_pos
  exact hw.criterion_lt_top hγ hφ

end Damping.Spectral
