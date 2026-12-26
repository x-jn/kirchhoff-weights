module

public import Weights.DomainPVM
public import Weights.DomainBump
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Frequency resolution of a nonnegative self-adjoint real operator

Push the bounded resolution forward under t ↦ √(t⁻¹−1).
The point t = 1 is retained. Injectivity of the inverse at minus one
will exclude any atom at t = 0.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory
open scoped InnerProductSpace unitInterval

/-- Frequency parameter on the spectrum of the bounded resolvent. -/
def resolventFrequency (t : I) : ℝ := Real.sqrt ((t : ℝ)⁻¹ - 1)

theorem resolventFrequency_measurable : Measurable resolventFrequency :=
  (measurable_subtypeVal.inv.sub measurable_const).sqrt

theorem resolventFrequency_nonneg (t : I) : 0 ≤ resolventFrequency t := Real.sqrt_nonneg _

theorem resolventFrequency_sq {t : I} (ht : (0 : ℝ) < t) :
    resolventFrequency t ^ 2 = (t : ℝ)⁻¹ - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr ((one_le_inv₀ ht).mpr t.property.2))

/-- The inverse change of variables on nonnegative frequencies. -/
def frequencyCoordinate (w : ℝ) : I :=
  ⟨(1 + w ^ 2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg w])⟩

theorem frequencyCoordinate_continuous : Continuous frequencyCoordinate := by
  unfold frequencyCoordinate
  exact Continuous.subtype_mk (Continuous.inv₀
    (continuous_const.add (continuous_id.pow 2)) (fun w => by dsimp; positivity)) _

theorem frequencyCoordinate_pos (w : ℝ) : 0 < (frequencyCoordinate w : ℝ) := by
  change 0 < (1 + w ^ 2)⁻¹
  positivity

theorem resolventFrequency_inverse {w : ℝ} (hw : 0 ≤ w) :
    resolventFrequency (frequencyCoordinate w) = w := by
  change Real.sqrt (((1 + w ^ 2)⁻¹)⁻¹ - 1) = _
  rw [inv_inv, add_sub_cancel_left, Real.sqrt_sq hw]

theorem frequencyCoordinate_inverse {t : I} (ht : (0 : ℝ) < t) :
    frequencyCoordinate (resolventFrequency t) = t := by
  apply Subtype.ext
  change (1 + resolventFrequency t ^ 2)⁻¹ = (t : ℝ)
  rw [resolventFrequency_sq ht, add_sub_cancel, inv_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E}

/-- Canonical scalar measure of the square-root frequency. -/
def frequencyMeasure (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) : Measure ℝ :=
  ((shiftedInverse_unit hA hn).scalarMeasure x).map resolventFrequency

instance (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) :
    IsFiniteMeasure (frequencyMeasure hA hn x) := by
  unfold frequencyMeasure
  infer_instance

/-- Frequency spectral projection of the actual real operator. -/
def frequencyProjection (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {s : Set ℝ} (hs : MeasurableSet s) : E →L[ℝ] E :=
  (shiftedInverse_unit hA hn).projection (resolventFrequency_measurable hs)

variable {s t : Set ℝ}

theorem frequencyMeasure_apply (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (hs : MeasurableSet s) :
    frequencyMeasure hA hn x s =
      (shiftedInverse_unit hA hn).scalarMeasure x (resolventFrequency ⁻¹' s) :=
  Measure.map_apply resolventFrequency_measurable hs

theorem frequencyMeasure_univ (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) :
    (frequencyMeasure hA hn x).real Set.univ = ‖x‖ ^ 2 := by
  rw [Measure.real_def, frequencyMeasure_apply hA hn x MeasurableSet.univ, Set.preimage_univ]
  exact (shiftedInverse_unit hA hn).scalarMeasure_univ x

theorem frequencyProjection_norm (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (x : E) :
    ‖frequencyProjection hA hn hs x‖ ^ 2 = (frequencyMeasure hA hn x).real s := by
  rw [Measure.real_def, frequencyMeasure_apply hA hn x hs]
  exact (shiftedInverse_unit hA hn).projection_norm (resolventFrequency_measurable hs) x

theorem frequencyProjection_symm (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (x y : E) :
    ⟪frequencyProjection hA hn hs x, y⟫_ℝ = ⟪x, frequencyProjection hA hn hs y⟫_ℝ :=
  (shiftedInverse_unit hA hn).projection_symm _ x y

theorem frequencyProjection_inter (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (x : E) :
    frequencyProjection hA hn ht (frequencyProjection hA hn hs x) =
      frequencyProjection hA hn (hs.inter ht) x :=
  (shiftedInverse_unit hA hn).projection_inter
    (resolventFrequency_measurable hs) (resolventFrequency_measurable ht) x

theorem frequencyProjection_disjoint (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) (x y : E) :
    ⟪frequencyProjection hA hn hs x, frequencyProjection hA hn ht y⟫_ℝ = 0 :=
  (shiftedInverse_unit hA hn).projection_disjoint _ _ (hst.preimage resolventFrequency) x y

theorem frequencyProjection_idempotent (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (x : E) :
    frequencyProjection hA hn hs (frequencyProjection hA hn hs x) =
      frequencyProjection hA hn hs x :=
  (shiftedInverse_unit hA hn).projection_idempotent _ x

theorem frequencyProjection_univ (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) : frequencyProjection hA hn MeasurableSet.univ x = x :=
  (shiftedInverse_unit hA hn).projection_univ x

theorem frequencyProjection_hasSum (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {ι : Type*} [Countable ι] {u : ι → Set ℝ} (x : E)
    (hm : ∀ i, MeasurableSet (u i)) (hd : Pairwise (fun i j => Disjoint (u i) (u j))) :
    HasSum (fun i => frequencyProjection hA hn (hm i) x)
      (frequencyProjection hA hn (MeasurableSet.iUnion hm) x) := by
  have he := (shiftedInverse_unit hA hn).projection_hasSum x
    (u := fun i => resolventFrequency ⁻¹' u i) (fun i => resolventFrequency_measurable (hm i))
    (fun _ _ hij => (hd hij).preimage resolventFrequency)
  unfold frequencyProjection
  simp only [Set.preimage_iUnion] at *
  exact he

theorem frequencyMeasure_projected (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hs : MeasurableSet s) (x : E) :
    frequencyMeasure hA hn (frequencyProjection hA hn hs x) =
      (frequencyMeasure hA hn x).restrict s := by
  ext t ht
  rw [Measure.restrict_apply ht, frequencyMeasure_apply hA hn _ ht,
    frequencyMeasure_apply hA hn _ (ht.inter hs)]
  unfold frequencyProjection
  rw [IsUnitOperator.scalarMeasure_projection,
    Measure.restrict_apply (resolventFrequency_measurable ht), Set.preimage_inter]

theorem frequencyMeasure_nonneg (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : E) :
    ∀ᵐ w ∂frequencyMeasure hA hn x, 0 ≤ w := by
  unfold frequencyMeasure
  exact (ae_map_iff resolventFrequency_measurable.aemeasurable
    (measurableSet_le measurable_const measurable_id)).mpr
      (Filter.Eventually.of_forall resolventFrequency_nonneg)

end Kirchhoff.Weights
