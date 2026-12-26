module

public import Weights.DomainRadial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Tactic.Linarith

/-!
# Differentiating a localized kernel in the radius

The L² datum is only integrated on a fixed slightly larger ball, where
it belongs to L¹. On the complement the derivative vanishes because the
kernel is identically zero throughout a neighbourhood of the given radius.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Radial

open Set Metric MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

private theorem radius_slice {K : ℝ → Space d → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) :
    Continuous (K r) :=
  continuousOn_univ.mp (hK.uncurry_left r hr)

/-- No bound on the kernel as the radius tends to zero is needed. -/
theorem hasDerivAt_kernelPair (x : Space d) (u : H Ω) (K K' : ℝ → Space d → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (Function.uncurry K') (Ioi 0 ×ˢ univ))
    (hd : ∀ r > 0, ∀ y, HasDerivAt (fun s => K s y) (K' r y) r)
    (hvan : ∀ r > 0, ∀ y, r ≤ ‖y - x‖ → K r y = 0)
    {r₀ : ℝ} (hr : 0 < r₀) :
    HasDerivAt (fun r => ∫ y, K r y * u y ∂μ Ω)
      (∫ y, K' r₀ y * u y ∂μ Ω) r₀ := by
  let J := Icc (r₀ / 2) (r₀ + 1)
  let B := closedBall x (r₀ + 1)
  have hJ : J ∈ 𝓝 r₀ := Icc_mem_nhds (half_lt_self hr) (lt_add_one _)
  have hpos (r : ℝ) (hr' : r ∈ J) : 0 < r := (half_pos hr).trans_le hr'.1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hfin : IsFiniteMeasure ((μ Ω).restrict B) :=
    isFiniteMeasure_restrict.mpr ((Measure.restrict_apply_le (μ := volume) Ω B).trans_lt
      (hB.measure_lt_top (μ := volume))).ne
  have hu : Integrable (⇑u) ((μ Ω).restrict B) :=
    ((Lp.memLp u).restrict B).integrable (by norm_num)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (radius_slice hK hr).continuousOn
  have hi : Integrable (fun y => K r₀ y * u y) ((μ Ω).restrict B) :=
    hu.bdd_mul (c := M) (radius_slice hK hr).aestronglyMeasurable
      ((ae_restrict_mem hB.measurableSet).mono hM)
  have hsub : J ×ˢ B ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    fun p hp => ⟨hpos p.1 hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn (hK'.mono hsub)
  have hd' : HasDerivAt (fun r => ∫ y in B, K r y * u y ∂μ Ω)
      (∫ y in B, K' r₀ y * u y ∂μ Ω) r₀ := by
    have hm : ∀ᶠ r in 𝓝 r₀,
        AEStronglyMeasurable (fun y => K r y * u y) ((μ Ω).restrict B) := by
      filter_upwards [hJ] with r hr'
      exact (radius_slice hK (hpos r hr')).aestronglyMeasurable.mul hu.aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun y => K' r₀ y * u y) ((μ Ω).restrict B) :=
      (radius_slice hK' hr).aestronglyMeasurable.mul hu.aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r y => K r y * u y) (F' := fun r y => K' r y * u y)
      (bound := fun y => C * ‖u y‖) hJ hm hi hm' ?_ (hu.norm.const_mul C) ?_).2
    · filter_upwards [ae_restrict_mem hB.measurableSet] with y hy r hr'
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (r,y) ⟨hr', hy⟩) (norm_nonneg _)
    · exact Eventually.of_forall fun y r hr' => (hd r (hpos r hr') y).mul_const (u y)
  have hz (y : Space d) (hy : y ∉ B) : ∀ᶠ r in 𝓝 r₀, K r y = 0 := by
    filter_upwards [hJ] with r hr'
    apply hvan r (hpos r hr') y
    have he : r₀ + 1 < dist y x := lt_of_not_ge hy
    rw [dist_eq_norm] at he
    exact hr'.2.trans he.le
  have hz' : ∀ y ∉ B, K' r₀ y * u y = 0 := by
    intro y hy
    have he : HasDerivAt (fun r => K r y) 0 r₀ :=
      (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq (hz y hy)
    rw [(hd r₀ hr y).unique he, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz'] at hd'
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [hJ] with r hr'
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have he : r₀ + 1 < dist y x := lt_of_not_ge hy
  rw [dist_eq_norm] at he
  rw [hvan r (hpos r hr') y (hr'.2.trans he.le), zero_mul]

end Kirchhoff.Weights.Domains.Radial
