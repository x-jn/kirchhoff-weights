module

public import Weights.DomainFrequency
public import Weights.DomainValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Frequency multipliers and closed real powers

The graph of A^q is cut out by an equation with continuous symbols
t^q and (1−t)^q on the resolvent spectrum. At q = 1 this is precisely
the graph of the original unbounded operator.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory
open scoped InnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : E →ₗ.[ℝ] E}

/-- A frequency multiplier evaluated at x via its scalar cyclic representation. -/
def HasFrequencyValue (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (f : ℝ → ℝ) (x z : E) : Prop :=
  (shiftedInverse_unit hA hn).HasValue (f ∘ resolventFrequency) x z

/-- The real power of A with exponent q acts by ω^(2q). -/
def HasSpectralPower (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (q : ℝ) (x z : E) : Prop :=
  HasFrequencyValue hA hn (fun w => w ^ (2 * q)) x z

variable {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
variable {f : ℝ → ℝ} {q : ℝ} {x z y : E}

theorem HasFrequencyValue.unique (hz : HasFrequencyValue hA hn f x z)
    (hy : HasFrequencyValue hA hn f x y) : z = y :=
  IsUnitOperator.HasValue.unique hz hy

theorem hasFrequencyValue_iff_memLp (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (hf : Measurable f) :
    (∃ z, HasFrequencyValue hA hn f x z) ↔ MemLp f 2 (frequencyMeasure hA hn x) := by
  rw [frequencyMeasure, memLp_map_measure_iff hf.aestronglyMeasurable
    resolventFrequency_measurable.aemeasurable]
  exact (shiftedInverse_unit hA hn).exists_hasValue_iff x _

theorem HasFrequencyValue.integrable_sq (hz : HasFrequencyValue hA hn f x z)
    (hf : Measurable f) :
    Integrable (fun w => f w ^ 2) (frequencyMeasure hA hn x) :=
  ((hasFrequencyValue_iff_memLp hA hn x hf).mp ⟨z, hz⟩).integrable_sq

theorem HasFrequencyValue.integral_sq (hz : HasFrequencyValue hA hn f x z)
    (hf : Measurable f) : ∫ w, f w ^ 2 ∂frequencyMeasure hA hn x = ‖z‖ ^ 2 := by
  rw [frequencyMeasure, integral_map resolventFrequency_measurable.aemeasurable
    (hf.pow_const 2).aestronglyMeasurable]
  exact IsUnitOperator.HasValue.integral_sq hz

theorem HasSpectralPower.unique (hz : HasSpectralPower hA hn q x z)
    (hy : HasSpectralPower hA hn q x y) : z = y := HasFrequencyValue.unique hz hy

theorem hasSpectralPower_iff_memLp (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (q : ℝ) :
    (∃ z, HasSpectralPower hA hn q x z) ↔
      MemLp (fun w : ℝ => w ^ (2 * q)) 2 (frequencyMeasure hA hn x) :=
  hasFrequencyValue_iff_memLp hA hn x (measurable_id.pow_const _)

/-- The continuous factors in the equality t^q ω^(2q) = (1−t)^q. -/
def shiftPower (hq : 0 ≤ q) : C(I, ℝ) :=
  ⟨fun t => (t : ℝ) ^ q, continuous_subtypeVal.rpow_const (fun _ => Or.inr hq)⟩

def complementPower (hq : 0 ≤ q) : C(I, ℝ) :=
  ⟨fun t => (1 - (t : ℝ)) ^ q,
    (continuous_const.sub continuous_subtypeVal).rpow_const (fun _ => Or.inr hq)⟩

theorem pos_of_unit_ne_zero {t : I} (ht : t ≠ 0) : (0 : ℝ) < t :=
  lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))

theorem shiftPower_ne_zero (hq : 0 ≤ q) (t : I) (ht : t ≠ 0) : shiftPower hq t ≠ 0 :=
  (Real.rpow_pos_of_pos (pos_of_unit_ne_zero ht) q).ne'

theorem shiftPower_mul (hq : 0 ≤ q) (t : I) (ht : t ≠ 0) :
    shiftPower hq t * resolventFrequency t ^ (2 * q) = complementPower hq t := by
  have hp := pos_of_unit_ne_zero ht
  change (t : ℝ) ^ q * resolventFrequency t ^ (2 * q) = (1 - (t : ℝ)) ^ q
  rw [Real.rpow_mul (resolventFrequency_nonneg t), Real.rpow_two,
    ← Real.mul_rpow hp.le (sq_nonneg _), resolventFrequency_sq hp,
    mul_sub, mul_inv_cancel₀ hp.ne', mul_one]

/-- For all real exponents q ≥ 0, the bounded regularization is equivalent
to membership in the full multiplier graph. -/
theorem hasSpectralPower_iff (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hq : 0 ≤ q) (x z : E) :
    HasSpectralPower hA hn q x z ↔
      (shiftedInverse_unit hA hn).calculus (shiftPower hq) z =
      (shiftedInverse_unit hA hn).calculus (complementPower hq) x :=
  (shiftedInverse_unit hA hn).hasValue_iff (shiftedInverse_injective hA hn)
    (f := (fun w : ℝ => w ^ (2 * q)) ∘ resolventFrequency)
    (shiftPower_ne_zero hq) (shiftPower_mul hq) x z

theorem hasSpectralPower_closed (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hq : 0 ≤ q) : IsClosed {p : E × E | HasSpectralPower hA hn q p.1 p.2} := by
  simp only [hasSpectralPower_iff hA hn hq]
  exact isClosed_eq (((shiftedInverse_unit hA hn).calculus (shiftPower hq)).continuous.comp
    continuous_snd) (((shiftedInverse_unit hA hn).calculus (complementPower hq)).continuous.comp
      continuous_fst)

theorem hasSpectralPower_zero (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x z : E) :
    HasSpectralPower hA hn 0 x z ↔ z = x := by
  have ha : shiftPower (q := 0) le_rfl = 1 := by
    ext t
    exact Real.rpow_zero (t : ℝ)
  have hb : complementPower (q := 0) le_rfl = 1 := by
    ext t
    exact Real.rpow_zero (1 - (t : ℝ))
  rw [hasSpectralPower_iff hA hn le_rfl, ha, hb, map_one]
  rfl

theorem hasSpectralPower_one (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x z : E) :
    HasSpectralPower hA hn 1 x z ↔ (x, z) ∈ A.graph := by
  have ha : shiftPower (q := 1) zero_le_one = IsUnitOperator.coordinate := by
    ext t
    exact Real.rpow_one (t : ℝ)
  have hb : complementPower (q := 1) zero_le_one = 1 - IsUnitOperator.coordinate := by
    ext t
    exact Real.rpow_one (1 - (t : ℝ))
  rw [hasSpectralPower_iff hA hn zero_le_one, ha, hb, map_sub, map_one,
    IsUnitOperator.calculus_coordinate, shiftedInverse_graph hA hn, map_add]
  change shiftedInverse hA hn z = x - shiftedInverse hA hn x ↔ _
  exact eq_sub_iff_add_eq

end Kirchhoff.Weights
