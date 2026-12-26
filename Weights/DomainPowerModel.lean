module

public import Weights.DomainTransfer
public import Weights.DomainPower
public import Damping.CyclicGraphData
public import Damping.DirectSumRootGraph
public import Damping.ClustersProjection

@[expose] public section

/-!
# Intrinsic graphs in any real multiplication representation

This comparison includes all measurable frequency multipliers, unbounded
weights, real powers and the Borel projections used to choose narrow clusters.
-/

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Damping Filter
open scoped InnerProductSpace unitInterval ENNReal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Y] {ν : Measure Y}
variable {A : E →ₗ.[ℝ] E} {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
variable {f : ℝ → ℝ} {x z : E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}

theorem hasFrequencyValue_iff_lintegral (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (hf : Measurable f) :
    (∃ z, HasFrequencyValue hA hn f x z) ↔
      (∫⁻ r, ENNReal.ofReal (f r ^ 2) ∂frequencyMeasure hA hn x) < ⊤ := by
  rw [hasFrequencyValue_iff_memLp hA hn x hf, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  have hp : (0 : ℝ → ℝ) ≤ᵐ[frequencyMeasure hA hn x] (fun r => f r ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  exact ⟨fun hi => (hasFiniteIntegral_iff_ofReal hp).mp hi.2,
    fun hi => ⟨(hf.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr hi⟩⟩

theorem frequencyDomain_eq_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E) (hf : Measurable f) :
    (∃ z, HasFrequencyValue hA hn f x z) ↔ Spectral.InDom U (fun y => f (ω y)) x := by
  rw [hasFrequencyValue_iff_lintegral hA hn x hf, Spectral.inDom_iff_scalarMeasure hU.1 hf,
    frequencyMeasure_eq_model hA hn hU]

theorem HasFrequencyValue.multiplies (hz : HasFrequencyValue hA hn f x z)
    (hU : Spectral.Represents A U ω) : Spectral.Multiplies U (fun y => f (ω y)) x z := by
  obtain ⟨v, hv, rfl⟩ := hz
  filter_upwards [cyclic_ae_model hA hn hU x v hv] with y hy
  have he : resolventFrequency (Spectral.compactFrequency (ω y)) = ω y :=
    Spectral.frequency_compactFrequency (hU.2.1 y)
  rw [hy, Function.comp_apply, he]

theorem hasFrequencyValue_iff_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (hf : Measurable f) (x z : E) :
    HasFrequencyValue hA hn f x z ↔ Spectral.Multiplies U (fun y => f (ω y)) x z := by
  refine ⟨fun hz => hz.multiplies hU, fun hz => ?_⟩
  obtain ⟨w, hw⟩ := (frequencyDomain_eq_model hA hn hU x hf).mpr ⟨z, hz⟩
  exact (hw.multiplies hU).unique hz ▸ hw

theorem hasSpectralPower_iff_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (q : ℝ) (x z : E) :
    HasSpectralPower hA hn q x z ↔ Spectral.Multiplies U (fun y => ω y ^ (2 * q)) x z :=
  hasFrequencyValue_iff_model hA hn hU (f := fun r => r ^ (2 * q)) (measurable_id.pow_const _) x z

theorem hasSpectralPower_iff_root_graph (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (q : ℝ) (x z : E) :
    HasSpectralPower hA hn q x z ↔
      (x, z) ∈ (Spectral.root U (fun y => ω y ^ (2 * q))).graph := by
  rw [hasSpectralPower_iff_model hA hn hU, Spectral.root_graph_iff]

theorem spectralPowerDomain_eq_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (q : ℝ) (x : E) :
    (∃ z, HasSpectralPower hA hn q x z) ↔ Spectral.InPower U ω q x :=
  frequencyDomain_eq_model hA hn hU x (f := fun r => r ^ (2 * q)) (measurable_id.pow_const _)

theorem frequencyProjection_eq_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) {s : Set ℝ} (hs : MeasurableSet s) :
    frequencyProjection hA hn hs = Clusters.projection U ω hU.1 s := by
  ext x
  apply U.injective
  apply Lp.ext
  let hs' := resolventFrequency_measurable hs
  have hp := cyclic_ae_model hA hn hU x
    (ScalarL2.chi ((shiftedInverse_unit hA hn).scalarMeasure x) hs')
    (ScalarL2.chi_ae hs')
  rw [← IsUnitOperator.projection_apply] at hp
  unfold frequencyProjection
  filter_upwards [hp, Clusters.projection_ae U ω hU.1 hs x] with y h1 h2
  have he : resolventFrequency (Spectral.compactFrequency (ω y)) = ω y :=
    Spectral.frequency_compactFrequency (hU.2.1 y)
  rw [h1, h2]
  by_cases hy : ω y ∈ s <;> simp [Set.mem_preimage, he, hy]

end Kirchhoff.Weights
