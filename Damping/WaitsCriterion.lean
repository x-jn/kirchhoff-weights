module

public import Damping.Waits

@[expose] public section

/-!
# The integral criterion as a nonnegative integral

Both directions of the dichotomy can use a single extended nonnegative
integral on the closed half-line. The equivalent real integrability
criterion is on the open half-line, since one endpoint has zero measure.
-/

noncomputable section
namespace Damping.Waits

open Filter MeasureTheory Set Topology

variable {γ φ : ℝ → ℝ} {θ a C : ℝ}

/-- The main integral, which can take the value `⊤`. -/
def criterion (γ φ : ℝ → ℝ) : ENNReal :=
  ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal ((1 + γ r) * (φ r + γ r) / r ^ 2)

private theorem measurableOn_high {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 1)) :
    AEMeasurable f (volume.restrict (Ici 1)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ici
  have hm : Monotone (fun z : Ici (1 : ℝ) => f z) :=
    fun x y hz => hf x.property y.property hz
  exact hm.measurable

theorem finite_iff (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1) ↔
      criterion γ φ < ⊤ := by
  let f := fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2
  have hg := measurableOn_high (hγ.mono (Ici_subset_Ici.mpr zero_le_one))
  have hp := measurableOn_high hφ
  have hm : AEStronglyMeasurable f (volume.restrict (Ici 1)) :=
    (((aemeasurable_const.add hg).mul (hp.add hg)).div
      (measurable_id.pow_const (2 : ℕ)).aemeasurable).aestronglyMeasurable
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ici 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr1 := mem_Ici.mp hr
    have hg0 := hγ0 r (zero_le_one.trans hr1)
    exact div_nonneg (mul_nonneg (add_nonneg zero_le_one hg0)
      (add_nonneg (hφ0 r hr1) hg0)) (sq_nonneg _)
  have hi := hasFiniteIntegral_iff_ofReal hn
  change IntegrableOn f (Ioi 1) ↔ _
  rw [← integrableOn_Ici_iff_integrableOn_Ioi (f := f) (μ := volume)
    (b := (1 : ℝ)) (by finiteness)]
  exact ⟨fun h => hi.mp h.2, fun h => ⟨hm, hi.mpr h⟩⟩

theorem infinite_iff (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x) :
    ¬ IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1) ↔
      criterion γ φ = ⊤ := by
  rw [finite_iff hγ hγ0 hφ hφ0, lt_top_iff_ne_top, not_not]

/-- The finite-integral branch of the waiting-time construction, directly
in terms of the nonnegative integral in the dichotomy. -/
theorem waits_of_finite (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hfin : criterion γ φ < ⊤) (ha : 1 < a) (hC : 1 ≤ C) (hθ : θ < 1)
    (hregular : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ t / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ C ≤ a ^ (k - 1) ∧ Admissible γ φ a C t k :=
  exists_admissible hγ hγ0 hφ hφ0 ((finite_iff hγ hγ0 hφ hφ0).mpr hfin) ha hC hθ hregular

end Damping.Waits
