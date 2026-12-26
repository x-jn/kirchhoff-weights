module

public import Weights.DomainLocalCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals supported in a single coordinate patch

Only the restriction of the measure to the open set is prescribed.
This suffices for the change of density and the equivalence of integrability
conditions, irrespective of the density off that patch.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Set Filter Function

variable {d : ℕ} {V : Set (Space d)} {ρ : Space d → ℝ} {ν : Measure (Space d)}

private theorem chart_density_ae (ho : IsOpen V) (hp : ∀ y ∈ V, 0 < ρ y)
    (f : Space d → ℝ) :
    (fun x => (ENNReal.ofReal (ρ x)).toReal • f x) =ᵐ[volume.restrict V]
      fun x => ρ x * f x := by
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp x hx).le]

theorem chart_integral_density (ho : IsOpen V) (hρ : ContinuousOn ρ V)
    (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (f : Space d → ℝ) (hs : ∀ x, x ∉ V → f x = 0) :
    (∫ x, f x ∂ν) = ∫ x, ρ x * f x := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (volume.restrict V) :=
    (hρ.aemeasurable ho.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict V, ENNReal.ofReal (ρ y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, hν,
    integral_withDensity_eq_integral_toReal_smul₀ hm ht]
  refine (integral_congr_ae (chart_density_ae ho hp f)).trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs x hx, mul_zero]

theorem chart_integrable_density_iff (ho : IsOpen V) (hρ : ContinuousOn ρ V)
    (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (f : Space d → ℝ) (hs : ∀ x, x ∉ V → f x = 0) :
    Integrable f ν ↔ Integrable (fun y => ρ y * f y) volume := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (volume.restrict V) :=
    (hρ.aemeasurable ho.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict V, ENNReal.ofReal (ρ y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h : Integrable f ν ↔ Integrable f (ν.restrict V) :=
    (integrableOn_iff_integrable_of_support_subset (support_subset_iff'.mpr hs)).symm
  rw [h, hν, integrable_withDensity_iff_integrable_smul₀' hm ht]
  refine (integrable_congr (chart_density_ae ho hp f)).trans ?_
  exact integrableOn_iff_integrable_of_support_subset
    (support_subset_iff'.mpr fun x hx => by rw [hs x hx, mul_zero])

end Kirchhoff.Weights.Domains.Chart
