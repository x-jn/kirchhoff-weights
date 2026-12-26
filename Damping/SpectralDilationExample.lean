module

public import Damping.SpectralDilationModel
public import Damping.SpectralDilationData
public import Damping.SpectralDilationLoss
public import Damping.SpectralDilationEvolution
public import Damping.SpectralOutcome

@[expose] public section

/-!
# Returning to the original operator after spatial normalization

The initial derivative has no extra amplitude. All data moments
survive the dilation. The integrated damping loss and its prescribed
upper bound are kept exactly as stated in the scaled problem.
-/

noncomputable section
namespace Damping.Spectral
open MeasureTheory Set Damping.Spectral.Dilation SpectralTail

universe u
variable {H Y : Type u} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A B : H →ₗ.[ℝ] H}
    {γ φ : ℝ → ℝ} {b ε : ℝ}

theorem OperatorExample.dilate {hB : IsSelfAdjoint B} {hm : Nonnegative B}
    (h : OperatorExample hB hm (drag b γ) (test b φ) ε)
    (hb : 0 < b) (hb' : b ≤ 1) (hγ : RegularDamping γ)
    (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hU : Represents A U ω) (hV : Represents B U (fun y => b * ω y)) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨T,hT,P,Q,hp,hq,hd,D,hD,hi,hl,hsol⟩ := h
  obtain ⟨hP,hQ,hdata⟩ := initial_data hb hb' hA hn hB hm hU hV hp hq hd
  obtain ⟨hM,hs,ht,_⟩ := hsol _ _ U _ hV
  have hg : drag b γ ∘ (fun y => b * ω y) = fun y => b * (γ ∘ ω) y :=
    funext fun y => drag_at hb γ (ω y)
  rw [hg] at hs hM
  refine ⟨b*T,mul_pos hb hT,fun t => b • P (t/b),fun t => Q (t/b),?_,?_,?_,?_⟩
  · simpa only [zero_div] using hP
  · simpa only [zero_div] using hQ
  · simpa only [zero_div] using hdata
  apply (hs.dilate hb hU).universal_loss (ht.dilate hb hU.2.1) hA hn hγ
  obtain ⟨hDc,hDi,hDe⟩ := loss hb hD hi
  exact ⟨fun t => b⁻¹ • D (t/b),hDc,fun t h =>
    (hM _ (scaled_time_mem hb h)).1.dilate_output hb,hDi,by rw [hDe]; exact hl⟩

/-- The reduced operator has a covering radius of one quarter. The
spectral model of the original graph is retained during the reduction. -/
theorem normalize_example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (h : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ), Represents A U ω →
      ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ B : H →ₗ.[ℝ] H, Represents B U (fun y => b * ω y) →
      ∀ hB : IsSelfAdjoint B, ∀ hm : Nonnegative B, SmallCover B →
        RegularDamping (drag b γ) → Weight (test b φ) → Converges (drag b γ) (test b φ) →
        OperatorExample hB hm (drag b γ) (test b φ) ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,μ,_,U,hU⟩ := representation_grid hA hn
  obtain ⟨b,hb,hb',B,hV,hB,hm,hcover⟩ := Dilation.normalize hU hrel
  have hg := regular hb hb' hγ
  have hw := weight hb hb' hφ
  have hi := (Waits.finite_iff hg.1 hg.2.1 hw.1 hw.2).mpr (Dilation.integral hb hb' hγ hφ hfin)
  exact (h _ _ U (grid s) hU b hb hb' B hV hB hm hcover hg hw hi).dilate
    hb hb' hγ hA hn hU hV

end Damping.Spectral
