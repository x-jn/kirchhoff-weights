module

public import Damping.SpectralPacketMeasure

@[expose] public section

/-!
# Initial profiles in a nonzero spectral window

The scaled displacement and velocity have constant initial values x
and v on the window. Recovering displacement divides by the actual
frequency, including at atoms on either endpoint.
-/

noncomputable section
namespace Damping.Sparse
open Damping.Clusters MeasureTheory Set Filter
open scoped ENNReal

variable {a b β : ℝ}

def profile (ha : 1 ≤ a) (b : ℝ) (hβ : 0 < β) (x : ℝ) : C(↥(Icc a b), ℝ) :=
  ⟨fun t => x / (Real.sqrt β * t.1),
    continuous_const.div (continuous_const.mul continuous_subtypeVal)
      (fun t => mul_ne_zero (Real.sqrt_pos.mpr hβ).ne'
        (zero_lt_one.trans_le (ha.trans t.property.1)).ne')⟩

theorem profile_bound (ha : 1 ≤ a) (b : ℝ) (hβ : 0 < β) (x : ℝ) :
    ‖profile ha b hβ x‖ ≤ |x| / Real.sqrt β := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  change ‖x / (Real.sqrt β * t.1)‖ ≤ _
  have hs := Real.sqrt_pos.mpr hβ
  have h := le_mul_of_one_le_right hs.le (ha.trans t.property.1)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs.trans_le h)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hs h

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
    (g : E) (ha : 1 ≤ a) (hab : a ≤ b) (hβ : 0 < β)

def packetPosition (x : ℝ) : E :=
  packetCLM U ω hω g hab (profile ha b hβ x)

theorem position_bound (hg : ‖g‖ = 1) (x : ℝ) :
    ‖packetPosition U ω hω g ha hab hβ x‖ ≤ |x| / Real.sqrt β := by
  refine (packetCLM_bound U ω hω g hab (profile ha b hβ x)).trans ?_
  rw [hg, one_mul]
  exact profile_bound ha b hβ x

theorem position_fixed (hg : projection U ω hω (Icc a b) g = g) (x : ℝ) :
    projection U ω hω (Icc a b) (packetPosition U ω hω g ha hab hβ x) =
      packetPosition U ω hω g ha hab hβ x :=
  projection_packetCLM U ω hω g hab measurableSet_Icc hg _

/-- The sum of the two scalar spectral measures is exactly the desired
initial density with respect to the actual spectral distribution of g. -/
theorem packet_measures (hg : projection U ω hω (Icc a b) g = g) (x v : ℝ) :
    spectralMeasure U ω (packetPosition U ω hω g ha hab hβ x) +
      spectralMeasure U ω ((v / β) • g) =
      (spectralMeasure U ω g).withDensity fun w =>
        ENNReal.ofReal ((x / (Real.sqrt β * w))^2 + (v / β)^2) := by
  rw [packetPosition, ← packetCLM_const U ω hω g hab (v / β),
    spectralMeasure_packetCLM, spectralMeasure_packetCLM]
  have hm : Measurable (fun _ : ℝ => ENNReal.ofReal ((v / β)^2)) :=
    measurable_const
  change (spectralMeasure U ω g).withDensity
      (fun w => ENNReal.ofReal ((profile ha b hβ x (projIcc a b hab w))^2)) +
    (spectralMeasure U ω g).withDensity
      (fun _ => ENNReal.ofReal ((v / β)^2)) = _
  rw [← withDensity_add_right _ hm]
  refine withDensity_congr_ae ?_
  filter_upwards [spectralMeasure_support U ω hω measurableSet_Icc hg] with w hw
  simp only [Pi.add_apply, projIcc_of_mem hab hw, profile]
  exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm

end Damping.Sparse
