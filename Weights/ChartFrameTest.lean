module

public import Weights.DomainTests

/-!
# Separation by compactly supported chart tests

Only compact sets contained in the open chart are required to have finite
measure. Thus cutoffs can be used with the chart measure without making
any assumption about its behaviour at the edge of the chart.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace ContDiff

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ} {V : Set (Space d)}

open MeasureTheory Filter

variable {μ : Measure (Space d)}

/-- Compactly supported real tests separate locally integrable functions
on an open chart for any Borel measure. -/
theorem ae_eq_zero_of_integral_test_mul_eq_zero {f : Space d → ℝ}
    (ho : IsOpen V) (hf : LocallyIntegrableOn f V μ)
    (h : ∀ φ : Test V, (∫ y, φ.f y * f y ∂μ) = 0) :
    ∀ᵐ y ∂μ, y ∈ V → f y = 0 := by
  refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf ?_
  intro g hg hs hi
  exact h ⟨g,hg,hs,hi⟩

theorem locallyIntegrableOn_of_memLp (ho : IsOpen V)
    (hfin : ∀ K : Set (Space d), IsCompact K → K ⊆ V → μ K < ⊤)
    (u : Space d → ℝ) (hu : MemLp u 2 μ) : LocallyIntegrableOn u V μ := by
  rw [locallyIntegrableOn_iff ho.isLocallyClosed]
  intro K hsub hK
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr (hfin K hK hsub).ne
  exact (hu.restrict K).integrable (by norm_num)

/-- It suffices that the norm of the testing vector be continuous.
The direction may depend measurably on the chart point. -/
theorem locallyIntegrableOn_inner_of_memLp (ho : IsOpen V)
    (hfin : ∀ K : Set (Space d), IsCompact K → K ⊆ V → μ K < ⊤)
    (u : Space d → Space d) (hu : MemLp u 2 μ)
    (g : Space d → Space d) (hm : AEStronglyMeasurable g μ)
    (hc : ContinuousOn (fun y => ‖g y‖) V) :
    LocallyIntegrableOn (fun y => ⟪g y,u y⟫) V μ := by
  have hb := (locallyIntegrableOn_of_memLp ho hfin _ hu.norm).continuousOn_mul hc
    ho.isLocallyClosed
  rw [locallyIntegrableOn_iff ho.isLocallyClosed] at hb ⊢
  intro K hsub hK
  refine Integrable.mono' (hb K hsub hK) ?_ (Eventually.of_forall fun y => norm_inner_le_norm ..)
  exact hm.restrict.inner hu.aestronglyMeasurable.restrict

theorem ae_eq_zero_of_memLp_test (ho : IsOpen V)
    (hfin : ∀ K : Set (Space d), IsCompact K → K ⊆ V → μ K < ⊤)
    {u : Space d → ℝ} (hu : MemLp u 2 μ)
    (h : ∀ φ : Test V, (∫ y, φ.f y * u y ∂μ) = 0) :
    ∀ᵐ y ∂μ, y ∈ V → u y = 0 :=
  ae_eq_zero_of_integral_test_mul_eq_zero ho (locallyIntegrableOn_of_memLp ho hfin u hu) h

end Kirchhoff.Weights.Domains.Chart
