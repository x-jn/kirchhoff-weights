module

public import Damping.DirectSumSquareRoot
public import Damping.DirectSumSupport

@[expose] public section

/-!
# Simultaneous real spectral resolution

A single multiplication representation describes both unbounded graphs,
the intrinsic frequency spectrum and the zero-mode sector.
-/
noncomputable section
open MeasureTheory Kirchhoff.Weights
namespace Damping.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ.[ℝ] H}

theorem real_spectral_resolution (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (DirectSum.measure μ),
        Represents A U (grid s) ∧
        (∀ x z : H, (x,z) ∈ (operatorSqrt hA hn).graph ↔ Multiplies U (grid s) x z) ∧
        operatorSpectrum (operatorSqrt hA hn) = ((DirectSum.measure μ).map (grid s)).support ∧
        (∀ᵐ y ∂DirectSum.measure μ, grid s y ∈ operatorSpectrum (operatorSqrt hA hn)) ∧
        (DirectSum.measure μ {y | grid s y = 0} ≠ 0 ↔
          ∃ x : H, ‖x‖ = 1 ∧ (x,0) ∈ A.graph) := by
  obtain ⟨s,μ,hfin,U,h⟩ := representation_grid hA (nonnegative_iff.mpr hn)
  let _ : ∀ i, IsFiniteMeasure (μ i) := hfin
  refine ⟨s,μ,hfin,U,h,h.operatorSqrt_graph hA hn,?_,?_,DirectSum.zero_frequency_iff_kernel h⟩
  · exact (operatorSqrt_spectrum hA hn).trans (DirectSum.frequency_eq_support h)
  · rw [operatorSqrt_spectrum]
    exact DirectSum.ae_mem_frequencySpectrum h

end Damping.Spectral
