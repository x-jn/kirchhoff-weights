module

public import Weights.DomainTests
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.NormNum

/-!
# The radius derivative against a possibly infinite chart measure

Only the common compact support must have finite measure. The kernel
derivative vanishes on its complement by uniqueness of the derivative.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

private theorem radius_slice {K : ℝ → Space d → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) :
    Continuous (K r) :=
  continuousOn_univ.mp (hK.uncurry_left r hr)

/-- No bound on the kernel as the radius tends to zero is needed. -/
theorem hasDerivAt_kernelPair {ν : Measure (Space d)} {s : Set (Space d)}
    (hs : IsCompact s) (hν : ν s ≠ ⊤) (u : Lp ℝ 2 ν) (K K' : ℝ → Space d → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ univ))
    (hK' : ContinuousOn (Function.uncurry K') (Ioi 0 ×ˢ univ))
    (hd : ∀ r > 0, ∀ y, HasDerivAt (fun s => K s y) (K' r y) r)
    (hvan : ∀ r > 0, ∀ y ∉ s, K r y = 0)
    {r₀ : ℝ} (hr : 0 < r₀) :
    HasDerivAt (fun r => ∫ y, K r y * u y ∂ν)
      (∫ y, K' r₀ y * u y ∂ν) r₀ := by
  let J := Icc (r₀ / 2) (r₀ + 1)
  have hJ : J ∈ 𝓝 r₀ := Icc_mem_nhds (half_lt_self hr) (lt_add_one _)
  have hpos (r : ℝ) (hr' : r ∈ J) : 0 < r := (half_pos hr).trans_le hr'.1
  have hfin : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hν
  have hu : Integrable (⇑u) (ν.restrict s) :=
    ((Lp.memLp u).restrict s).integrable (by norm_num)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (radius_slice hK hr).continuousOn
  have hi : Integrable (fun y => K r₀ y * u y) (ν.restrict s) :=
    hu.bdd_mul (c := M) (radius_slice hK hr).aestronglyMeasurable
      ((ae_restrict_mem hs.measurableSet).mono hM)
  have hsub : J ×ˢ s ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    fun p hp => ⟨hpos p.1 hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn (hK'.mono hsub)
  have hd' : HasDerivAt (fun r => ∫ y in s, K r y * u y ∂ν)
      (∫ y in s, K' r₀ y * u y ∂ν) r₀ := by
    have hm : ∀ᶠ r in 𝓝 r₀,
        AEStronglyMeasurable (fun y => K r y * u y) (ν.restrict s) := by
      filter_upwards [hJ] with r hr'
      exact (radius_slice hK (hpos r hr')).aestronglyMeasurable.mul hu.aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun y => K' r₀ y * u y) (ν.restrict s) :=
      (radius_slice hK' hr).aestronglyMeasurable.mul hu.aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r y => K r y * u y) (F' := fun r y => K' r y * u y)
      (bound := fun y => C * ‖u y‖) hJ hm hi hm' ?_ (hu.norm.const_mul C) ?_).2
    · filter_upwards [ae_restrict_mem hs.measurableSet] with y hy r hr'
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (r,y) ⟨hr', hy⟩) (norm_nonneg _)
    · exact Eventually.of_forall fun y r hr' => (hd r (hpos r hr') y).mul_const (u y)
  have hz (y : Space d) (hy : y ∉ s) : ∀ᶠ r in 𝓝 r₀, K r y = 0 := by
    filter_upwards [hJ] with r hr'
    exact hvan r (hpos r hr') y hy
  have hz' : ∀ y ∉ s, K' r₀ y * u y = 0 := by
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
  rw [hvan r (hpos r hr') y hy, zero_mul]

end Kirchhoff.Weights.Domains.Chart
