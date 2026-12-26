module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Sum

@[expose] public section

/-!
# The measure of an arbitrary disjoint union

The sigma algebra on a dependent sum is the final sigma algebra for its
inclusions. This lets us choose a measurable hull on each fibre independently.
An uncountable sum of measures on a common space need not have this property.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Damping.DirectSum

variable {ι X : Type*} [MeasurableSpace X]

/-- The inclusion of a fixed fibre in the disjoint union. -/
abbrev incl (i : ι) (x : X) : (Σ _ : ι, X) := ⟨i,x⟩

/-- Each summand is a measurable subspace, with no restriction on the index set. -/
theorem measurableSet_iff {s : Set (Σ _ : ι, X)} :
    MeasurableSet s ↔ ∀ i : ι, MeasurableSet ((incl i) ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

theorem measurable_mk (i : ι) : Measurable (incl i : X → Σ _ : ι, X) :=
  fun _ hs => measurableSet_iff.mp hs i

theorem measurable_iff {Z : Type*} [MeasurableSpace Z] {f : (Σ _ : ι, X) → Z} :
    Measurable f ↔ ∀ i : ι, Measurable (fun x : X => f ⟨i, x⟩) :=
  ⟨fun h i => h.comp (measurable_mk i),
   fun h _ hs => measurableSet_iff.mpr fun i => h i hs⟩

/-- The disjoint union of the spectral measures of cyclic vectors. -/
def measure (μ : ι → Measure X) : Measure (Σ _ : ι, X) :=
  Measure.sum (fun i => (μ i).map (incl i))

variable {μ : ι → Measure X}

/-- The formula holds even for an arbitrary subset, since the fibrewise
measurable hulls can be combined into a single measurable set. -/
theorem measure_apply (μ : ι → Measure X) (s : Set (Σ _ : ι, X)) :
    measure μ s = ∑' i, μ i ((incl i) ⁻¹' s) := by
  let t : Set (Σ _ : ι, X) := {z | z.2 ∈ toMeasurable (μ z.1) ((incl z.1) ⁻¹' s)}
  have ht : MeasurableSet t :=
    measurableSet_iff.mpr fun i => measurableSet_toMeasurable (μ i) ((incl i) ⁻¹' s)
  have hst : s ⊆ t := by
    rintro ⟨i, x⟩ hx
    exact subset_toMeasurable (μ i) ((incl i) ⁻¹' s) hx
  refine le_antisymm ((measure_mono hst).trans ?_) ?_
  · rw [measure, Measure.sum_apply _ ht]
    exact le_of_eq (tsum_congr fun i =>
      (Measure.map_apply (measurable_mk i) ht).trans
        (measure_toMeasurable (μ := μ i) ((incl i) ⁻¹' s)))
  · refine le_trans ?_ (Measure.le_sum_apply (fun i => (μ i).map (incl i)) s)
    exact tsum_le_tsum fun i =>
      Measure.le_map_apply (measurable_mk i).aemeasurable s

theorem ae_iff {p : (Σ _ : ι, X) → Prop} :
    (∀ᵐ z ∂measure μ, p z) ↔ ∀ i, ∀ᵐ x ∂μ i, p ⟨i, x⟩ := by
  simp only [MeasureTheory.ae_iff, measure_apply, tsum_eq_zero_iff]
  rfl

theorem lintegral_eq_tsum {f : (Σ _ : ι, X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂measure μ = ∑' i, ∫⁻ x, f ⟨i, x⟩ ∂μ i := by
  rw [measure, lintegral_sum_measure]
  exact tsum_congr fun i => lintegral_map hf (measurable_mk i)

end Damping.DirectSum
