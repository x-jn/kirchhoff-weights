module

public import Damping.ModalFrequency
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Variation control for a locally Lipschitz Kirchhoff law

A Lipschitz constant is used only on the range of the scalar trajectory
under consideration. All integrands are continuous on the time interval.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

namespace Damping.Modal

variable {a b t L : ℝ} {S S' m : ℝ → ℝ}

/-- The accumulated variation used in the Osgood argument. -/
def variation (L a : ℝ) (S' : ℝ → ℝ) (t : ℝ) : ℝ :=
  L * ∫ s in a..t, |S' s|

@[simp] theorem variation_initial : variation L a S' a = 0 := by simp [variation]

theorem continuousOn_variation (L : ℝ) (hab : a ≤ b) (hS' : ContinuousOn S' (Icc a b)) :
    ContinuousOn (variation L a S') (Icc a b) := by
  have h : IntegrableOn (fun t => |S' t|) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hS'.abs.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le hab] at hc
  exact continuousOn_const.mul hc

theorem hasDerivWithinAt_variation (L : ℝ) (hS' : ContinuousOn S' (Icc a b))
    (ht : t ∈ Ico a b) :
    HasDerivWithinAt (variation L a S') (L * |S' t|) (Ici t) t := by
  have hti : t ∈ Icc a b := Ico_subset_Icc_self ht
  have hInt : IntervalIntegrable (fun s => |S' s|) volume a t :=
    (hS'.abs.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1
  have : Fact (t ∈ Icc a b) := ⟨hti⟩
  have hD : HasDerivWithinAt (fun u => ∫ s in a..u, |S' s|) |S' t| (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hInt
      (hS'.abs.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hS'.abs t hti)
  exact (hD.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))).const_mul L

/-- The upper increment condition for a locally Lipschitz coefficient. -/
theorem increment_le_variation {K : ℝ≥0}
    (hS : ContinuousOn S (Icc a b)) (hS' : ContinuousOn S' (Icc a b))
    (hSd : ∀ t ∈ Ico a b, HasDerivWithinAt S (S' t) (Ici t) t)
    (hm : LipschitzOnWith K m (S '' Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc t b) :
    m (S s) - m (S t) ≤ variation K a S' s - variation K a S' t := by
  have hint : IntervalIntegrable S' volume t s :=
    (hS'.mono (Icc_subset_Icc ht.1 hs.2)).intervalIntegrable_of_Icc hs.1
  have hinta : IntervalIntegrable (fun t => |S' t|) volume a t :=
    (hS'.abs.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hintb : IntervalIntegrable (fun t => |S' t|) volume t s :=
    (hS'.abs.mono (Icc_subset_Icc ht.1 hs.2)).intervalIntegrable_of_Icc hs.1
  have hST := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    (hS.mono (Icc_subset_Icc ht.1 hs.2))
    (fun u hu => (hSd u ⟨ht.1.trans hu.1.le, hu.2.trans_le hs.2⟩).Ioi_of_Ici) hint
  have hbound := intervalIntegral.norm_integral_le_integral_norm
    (f := S') (μ := volume) hs.1
  rw [hST] at hbound
  simp only [Real.norm_eq_abs] at hbound
  have hmst := hm.dist_le_mul (S s) (mem_image_of_mem S ⟨ht.1.trans hs.1, hs.2⟩)
    (S t) (mem_image_of_mem S ht)
  rw [Real.dist_eq, Real.dist_eq] at hmst
  unfold variation
  rw [← intervalIntegral.integral_add_adjacent_intervals hinta hintb]
  have hK := mul_le_mul_of_nonneg_left hbound K.coe_nonneg
  linarith only [hK, hmst, le_abs_self (m (S s) - m (S t))]

end Damping.Modal
