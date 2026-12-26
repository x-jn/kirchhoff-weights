module

public import Damping.DiniData
public import Damping.Statement
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Scalar spectral measures in a multiplication representation

The resolution acts by multiplication by indicators of frequency preimages.
The squared norm of the projection is the mass of the corresponding set.
The formulas apply to arbitrary measures and permit atoms at the cutoff.
-/

noncomputable section
open Set MeasureTheory

namespace Damping.Dini

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  {ν : Measure Y} {ω : Y → ℝ} {u : Y → E} {ψ : ℝ → ℝ}

/-- Push the squared spectral amplitude forward by the frequency function. -/
def spectralMeasure (ν : Measure Y) (ω : Y → ℝ) (u : Y → E) : Measure ℝ :=
  Measure.map ω (ν.withDensity fun y => ENNReal.ofReal (‖u y‖ ^ 2))

theorem spectralMeasure_apply (hω : Measurable ω) {s : Set ℝ} (hs : MeasurableSet s) :
    spectralMeasure ν ω u s =
      ∫⁻ y in ω ⁻¹' s, ENNReal.ofReal (‖u y‖ ^ 2) ∂ν := by
  rw [spectralMeasure, Measure.map_apply hω hs, withDensity_apply _ (hω hs)]

theorem spectralMeasure_projection (hω : Measurable ω)
    (hu : Integrable (fun y => ‖u y‖ ^ 2) ν) {s : Set ℝ} (hs : MeasurableSet s) :
    spectralMeasure ν ω u s = ENNReal.ofReal (∫ y in ω ⁻¹' s, ‖u y‖ ^ 2 ∂ν) := by
  rw [spectralMeasure_apply hω hs]
  exact (ofReal_integral_eq_lintegral_ofReal hu.integrableOn
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm

theorem spectralMeasure_finite (hω : Measurable ω)
    (hu : Integrable (fun y => ‖u y‖ ^ 2) ν) : IsFiniteMeasure (spectralMeasure ν ω u) := by
  constructor
  rw [spectralMeasure_projection hω hu MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem spectralMeasure_nonneg_support (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y) :
    spectralMeasure ν ω u (Iio 0) = 0 := by
  have he : ω ⁻¹' Iio 0 = ∅ := by
    ext y
    simp [not_lt_of_ge (hω0 y)]
  rw [spectralMeasure_apply hω measurableSet_Iio, he]
  simp

/-- A high-frequency exponential moment, with no arbitrary convention at
discontinuities or at the lower endpoint. -/
def spectralMoment (μ : Measure ℝ) (k : ℕ) (ψ : ℝ → ℝ) : ENNReal :=
  ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (ψ x) * x ^ k) ∂μ

theorem spectralMoment_eq (hω : Measurable ω)
    (hu : AEStronglyMeasurable u ν) (hψ : MonotoneOn ψ (Ici 1)) (k : ℕ) :
    spectralMoment (spectralMeasure ν ω u) k ψ =
      ∫⁻ y in {y | 1 ≤ ω y},
        ENNReal.ofReal (‖u y‖ ^ 2 * (Real.exp (ψ (ω y)) * (ω y) ^ k)) ∂ν := by
  let F := fun x : ℝ => ENNReal.ofReal (Real.exp (ψ (max 1 x)) * x ^ k)
  have hm : Monotone (fun x : ℝ => ψ (max 1 x)) :=
    fun _ _ hxy => hψ (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max le_rfl hxy)
  have hF : Measurable F :=
    ((Real.continuous_exp.measurable.comp hm.measurable).mul
      (measurable_id.pow_const k)).ennreal_ofReal
  have he : spectralMoment (spectralMeasure ν ω u) k ψ =
      ∫⁻ x in Ici (1 : ℝ), F x ∂spectralMeasure ν ω u := by
    refine setLIntegral_congr_fun measurableSet_Ici ?_
    intro x hx
    dsimp only [F]
    rw [max_eq_right (mem_Ici.mp hx)]
  have hd : AEMeasurable (fun y => ENNReal.ofReal (‖u y‖ ^ 2)) ν :=
    (hu.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [he, spectralMeasure, setLIntegral_map measurableSet_Ici hF hω,
    setLIntegral_withDensity_eq_lintegral_mul₀ (g := fun y => F (ω y))
      (s := ω ⁻¹' Ici 1) hd (hF.comp hω).aemeasurable (hω measurableSet_Ici)]
  refine setLIntegral_congr_fun (hω measurableSet_Ici) ?_
  intro y hy
  dsimp only [Pi.mul_apply, F]
  rw [max_eq_right (show 1 ≤ ω y from hy), ENNReal.ofReal_mul (sq_nonneg _)]

end Damping.Dini
