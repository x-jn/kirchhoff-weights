module

public import Weights.PhaseSpectralSelect
public import Damping.SpectralDilationExample
public import Damping.SpectralDilationSubset

@[expose] public section

/-!
# Keeping the selected eigenfrequencies under spatial dilation

The graph identity transports the same nonzero eigenvectors. The
criterion, data integrals, dissipated energy and the terminal
conclusion are transported by the general dilation theorems.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Damping Damping.Spectral MeasureTheory Set

universe u
variable {H Y : Type u} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A B : H →ₗ.[ℝ] H}
    {γ φ : ℝ → ℝ} {b x ε : ℝ}

theorem eigen_dilate (hA : Damping.Spectral.Represents A U ω)
    (hB : Damping.Spectral.Represents B U (fun y => b * ω y)) (hb : 0 < b)
    (hx : x ∈ eigenfrequencies A) : b*x ∈ eigenfrequencies B := by
  obtain ⟨hx,v,hv,hg⟩ := hx
  refine ⟨mul_nonneg hb.le hx,v,hv,?_⟩
  rw [mul_pow,mul_smul]
  exact (Dilation.graph_iff hA hB hb _ _).mp hg

variable [CompleteSpace H]

theorem normalize_example (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : RelativelyDense (eigenfrequencies A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
      Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
      ∀ (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B) (hm : Nonnegative B), Covered B →
        OperatorExample hB hm (Dilation.drag b γ) (Dilation.test b φ) ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,μ,_,U,hU⟩ := representation_grid hA hn
  obtain ⟨b,hb,hb',B,hV,hB,hm,L,hL,hcover⟩ := Dilation.normalize_subset hU _ hrel
  have hg := Dilation.regular hb hb' hγ
  have hw := Dilation.weight hb hb' hφ
  have hi := (Waits.finite_iff hg.1 hg.2.1 hw.1 hw.2).mpr
    (Dilation.integral hb hb' hγ hφ hfin)
  have hc : Covered B := by
    refine ⟨L,hL,?_⟩
    intro t ht
    obtain ⟨x,hx,hd⟩ := hcover t ht
    exact ⟨b*x,eigen_dilate hU hV hb hx,hd⟩
  exact (h b hb hb' hg hw hi B hB hm hc).dilate hb hb' hγ hA hn hU hV

end Kirchhoff.Weights.Phase.Atomic
