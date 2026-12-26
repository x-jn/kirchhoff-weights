module

public import Damping.ModalBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Time primitive for coefficient comparison

Extension by endpoint values gives a derivative on the whole real line,
so the initial point of a compact interval needs no limiting argument.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.Local.Uniqueness

variable {a b : ℝ} {c d F : ℝ → ℝ}

/-- Primitive of the squared coefficient difference on a compact interval. -/
theorem sq_primitive (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hd : ContinuousOn d (Icc a b)) :
    ∃ F : ℝ → ℝ, F a = 0 ∧ ContinuousOn F (Icc a b) ∧ MonotoneOn F (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt F ((c t - d t) ^ 2) t := by
  let clip := fun t => min (max a t) b
  have hclip : Continuous clip :=
    (continuous_const.max continuous_id).min continuous_const
  have hmem (t : ℝ) : clip t ∈ Icc a b :=
    ⟨le_min (le_max_left _ _) hab, min_le_right _ _⟩
  let f := fun t => (c (clip t) - d (clip t)) ^ 2
  have hcont : Continuous f :=
    ((hc.comp_continuous hclip hmem).sub (hd.comp_continuous hclip hmem)).pow 2
  let F := fun t => ∫ s in a..t, f s
  have hder (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  refine ⟨F, by simp [F], (show Continuous F from continuous_iff_continuousAt.mpr
    (fun t => (hder t).continuousAt)).continuousOn, ?_, ?_⟩
  · intro t _ s _ h
    have hpos : 0 ≤ ∫ r in t..s, f r :=
      intervalIntegral.integral_nonneg_of_forall h (fun r => sq_nonneg _)
    dsimp [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a t) (hcont.intervalIntegrable t s)]
    exact le_add_of_nonneg_right hpos
  · intro t ht
    simpa only [f, clip, max_eq_right ht.1, min_eq_left ht.2] using hder t

/-- Gronwall applied once to the common coefficient, without taking a
supremum over spectral modes. -/
theorem eqOn_of_sq_bound {M : ℝ} (hzero : F a = 0) (hF : ContinuousOn F (Icc a b))
    (hmF : MonotoneOn F (Icc a b))
    (hF' : ∀ t ∈ Icc a b, HasDerivAt F ((c t - d t) ^ 2) t)
    (h : ∀ t ∈ Icc a b, (c t - d t) ^ 2 ≤ M * F t) : EqOn c d (Icc a b) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hFg : F t ≤ F a * Real.exp (M * t - M * a) := by
    apply Modal.growth_of_upper_support (p := fun s => M * s) (p' := fun _ => M)
      ht.1 (hF.mono hsub) (continuousOn_const.mul continuousOn_id)
    · intro s _
      simpa using (hasDerivWithinAt_id s (Ici s)).const_mul M
    · intro s hs
      have hs' := hsub (Ico_subset_Icc_self hs)
      exact ⟨F, _, rfl, fun _ _ => le_rfl, (hF' s hs').hasDerivWithinAt, h s hs'⟩
  have hz : F t = 0 := le_antisymm (by simpa [hzero] using hFg)
    (hzero ▸ hmF (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  have hh := h t ht
  rw [hz, mul_zero] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

end Damping.Local.Uniqueness
