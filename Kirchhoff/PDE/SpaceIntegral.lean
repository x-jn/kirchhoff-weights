module

public import Kirchhoff.Statement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Differentiation of spatial integrals on the physical strip

Compact subintervals give a common integrable bound on the time difference
quotients, including the one-sided quotients at the initial time.
-/

open MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

namespace Kirchhoff

variable {u v : ℝ → ℝ → ℝ} {T t : ℝ}

theorem continuousOn_spaceSlice
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    (ht : t ∈ Ico 0 T) : ContinuousOn (u t) (Icc 0 π) :=
  hu.comp (f := fun x => (t, x)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx => ⟨ht, hx⟩)

theorem continuousOn_timeSlice
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    {x : ℝ} (hx : x ∈ Icc 0 π) : ContinuousOn (fun r => u r x) (Ico 0 T) :=
  hu.comp (f := fun r => (r, x)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ hr => ⟨hr, hx⟩)

theorem integrableOn_spaceSlice
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    (ht : t ∈ Ico 0 T) : IntegrableOn (u t) (Ioo 0 π) :=
  (continuousOn_spaceSlice hu ht).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem spaceBound
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    {b : ℝ} (hb : b < T) :
    ∃ C : ℝ, ∀ r ∈ Icc 0 b, ∀ x ∈ Ioo 0 π, ‖u r x‖ ≤ C := by
  have hc : ContinuousOn (Function.uncurry u) (Icc 0 b ×ˢ Icc 0 π) :=
    hu.mono (fun _ hp => ⟨Icc_subset_Ico_right hb hp.1, hp.2⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨C, fun r hr x hx => hC (r, x) ⟨hr, Ioo_subset_Icc_self hx⟩⟩

theorem continuousOn_spaceIntegral
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π)) :
    ContinuousOn (fun r => ∫ x in Ioo 0 π, u r x) (Ico 0 T) := by
  intro t ht
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨C, hC⟩ := spaceBound hu hb
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (integrableOn_spaceSlice hu hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)]
      with r hr hrb
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC r ⟨hr.1, le_of_lt hrb⟩ x hx
  · exact integrable_const C
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (continuousOn_timeSlice hu (Ioo_subset_Icc_self hx) t ht).tendsto

theorem hasDerivWithinAt_spaceIntegral
    (hu : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π))
    (hv : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ Icc 0 π))
    (hd : ∀ r ∈ Ico 0 T, ∀ x ∈ Ioo 0 π, HasDerivWithinAt (fun s => u s x) (v r x) (Ici 0) r)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => ∫ x in Ioo 0 π, u r x) (∫ x in Ioo 0 π, v t x) (Ici 0) t := by
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨C, hC⟩ := spaceBound hv hb
  have hnear : ∀ᶠ r in 𝓝[Ici 0 \ {t}] t, r ∈ Icc 0 b ∧ r ≠ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)]
      with r hr hrb
    exact ⟨⟨hr.1, le_of_lt hrb⟩, hr.2⟩
  let F := fun r x => slope (fun s => u s x) t r
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun r => ∫ x in Ioo 0 π, F r x) (𝓝[Ici 0 \ {t}] t)
      (𝓝 (∫ x in Ioo 0 π, v t x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [hnear] with r hr
      have hcont : ContinuousOn (F r) (Icc 0 π) := by
        simp only [F, slope_def_field]
        exact ((continuousOn_spaceSlice hu (Icc_subset_Ico_right hb hr.1)).sub
          (continuousOn_spaceSlice hu ht)).div_const _
      exact (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [hnear] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hd' : ∀ s ∈ Icc 0 b, HasDerivWithinAt (fun q => u q x) (v s x) (Icc 0 b) s :=
        fun s hs => (hd s (Icc_subset_Ico_right hb hs) x hx).mono fun _ hq => hq.1
      dsimp only [F]
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr.2))]
      exact (convex_Icc (𝕜 := ℝ) 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun s => v s x) hd' (fun s hs => hC s hs x hx) ⟨ht.1, htb.le⟩ hr.1
    · exact integrable_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht x hx)
  apply hlim.congr'
  filter_upwards [hnear] with r hr
  simp only [F, slope_def_field]
  rw [integral_div, integral_sub (integrableOn_spaceSlice hu (Icc_subset_Ico_right hb hr.1))
    (integrableOn_spaceSlice hu ht)]

end Kirchhoff
