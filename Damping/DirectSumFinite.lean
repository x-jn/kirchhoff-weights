module

public import Damping.DirectSumMeasure

@[expose] public section

/-!
# Testing nonzero sets on an arbitrary disjoint union

A measurable set of positive measure meets a single measurable
component in positive measure. The latter component can be chosen
without a countable cover of the whole space.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Damping.DirectSum

variable {ι X : Type*} [MeasurableSpace X] {μ : ι → Measure X}

/-- A set supported in one component has precisely its component measure. -/
theorem measure_inter_fibre (μ : ι → Measure X) (B : Set (Σ _ : ι, X)) (i : ι) :
    measure μ (B ∩ {z | z.1 = i}) = μ i ((incl i) ⁻¹' B) := by
  rw [measure_apply, tsum_eq_single i]
  · simp
  · intro j hj
    have h : incl j ⁻¹' (B ∩ {z : Σ _ : ι, X | z.1 = i}) = (∅ : Set X) := by
      ext x
      simp [hj]
    rw [h, measure_empty]

theorem measurableSet_fibre (i : ι) : MeasurableSet {z : Σ _ : ι, X | z.1 = i} := by
  refine measurableSet_iff.mpr fun j => ?_
  by_cases hj : j = i <;> simp [hj]

theorem exists_finite_subset [∀ i, IsFiniteMeasure (μ i)]
    {B : Set (Σ _ : ι, X)} (hB : MeasurableSet B) (hne : measure μ B ≠ 0) :
    ∃ S ⊆ B, MeasurableSet S ∧ 0 < measure μ S ∧ measure μ S < ∞ := by
  have h : ∃ i, μ i ((incl i) ⁻¹' B) ≠ 0 := by
    by_contra! hn
    exact hne (by rw [measure_apply]; simp [hn])
  obtain ⟨i, hi⟩ := h
  refine ⟨B ∩ {z | z.1 = i}, inter_subset_left, hB.inter (measurableSet_fibre i), ?_⟩
  rw [measure_inter_fibre]
  exact ⟨pos_iff_ne_zero.mpr hi, measure_lt_top _ _⟩

end Damping.DirectSum
