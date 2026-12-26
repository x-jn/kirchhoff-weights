module

public import Damping.ArcsLoss

@[expose] public section

/-!
# Comparing loss integrals over different intervals

The periodic model suffices on its own period. Only the velocity
comparison on the overlap of the two arcs is used. The movement of
the upper endpoint pays the rate bound of the longer arc.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Set MeasureTheory Damping.Arcs

variable {D D' T M N : ℝ} {f g : ℝ → ℝ}

theorem ordered (hD : 0 ≤ D) (hDD' : D ≤ D')
    (hf : ContinuousOn f (Icc 0 D)) (hg : ContinuousOn g (Icc 0 D'))
    (hdiff : ∀ t ∈ Icc 0 D, |f t - g t| ≤ N) (hM : ∀ t ∈ Icc 0 D', |g t| ≤ M) :
    |(∫ t in (0:ℝ)..D, f t) - ∫ t in (0:ℝ)..D', g t| ≤ N * D + M * |D-D'| := by
  have hD' := hD.trans hDD'
  have hsmall := integral_sub_le_moving (T := D) (D' := D) (D := D)
    ⟨hD,le_rfl⟩ ⟨hD,le_rfl⟩ hf (hg.mono (Icc_subset_Icc_right hDD')) hdiff
    (fun t ht => hM t (Icc_subset_Icc_right hDD' ht))
  rw [sub_self,abs_zero,mul_zero,add_zero] at hsmall
  have ht := hg.intervalIntegrable_of_Icc (μ := volume) hD'
  have hu := (hg.mono (Icc_subset_Icc_right hDD')).intervalIntegrable_of_Icc
    (μ := volume) hD
  refine (abs_sub_le _ (∫ t in (0:ℝ)..D, g t) _).trans (add_le_add hsmall ?_)
  rw [intervalIntegral.integral_interval_sub_left hu ht,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht'
  rw [uIoc_of_ge hDD'] at ht'
  exact (Real.norm_eq_abs _).trans_le (hM t ⟨hD.trans ht'.1.le,ht'.2⟩)

theorem compare (hD : D ∈ Icc 0 T) (hD' : D' ∈ Icc 0 T) (hN : 0 ≤ N)
    (hf : ContinuousOn f (Icc 0 D)) (hg : ContinuousOn g (Icc 0 D'))
    (hdiff : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 D' → |f t - g t| ≤ N)
    (hM : ∀ t ∈ Icc 0 D, |f t| ≤ M) (hM' : ∀ t ∈ Icc 0 D', |g t| ≤ M) :
    |(∫ t in (0:ℝ)..D, f t) - ∫ t in (0:ℝ)..D', g t| ≤ N * T + M * |D-D'| := by
  rcases le_total D D' with h|h
  · exact (ordered hD.1 h hf hg (fun t ht => hdiff t ht (Icc_subset_Icc_right h ht)) hM').trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hD.2 hN) _)
  rw [abs_sub_comm,abs_sub_comm D]
  exact (ordered hD'.1 h hg hf (fun t ht => (abs_sub_comm ..).trans_le
    (hdiff t (Icc_subset_Icc_right h ht) ht)) hM).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hD'.2 hN) _)

variable {ι : Type*} {I : Finset ι} {v w : ι → ℝ → ℝ} {d : ι → ℝ} {q U e t : ℝ}

def slope (U : ℝ) := 8 * U^2

def gain (U T : ℝ) := slope U * (T+U)

theorem slope_nonneg (U : ℝ) : 0 ≤ slope U := by unfold slope; positivity

theorem gain_nonneg (hU : 0 ≤ U) (hT : 0 ≤ T) : 0 ≤ gain U T :=
  mul_nonneg (slope_nonneg _) (add_nonneg hT hU)

theorem rate_diff (hq : 0 ≤ q) (hU : 0 ≤ U) (he : 0 ≤ e)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ q*U)
    (hv : ∑ i ∈ I, |v i t| ≤ U) (hw : ∑ i ∈ I, |w i t| ≤ U)
    (hvw : ∀ i ∈ I, |v i t-w i t| ≤ e) :
    |rate I d v t-rate I d w t| ≤ slope U * q * e := by
  apply (rate_sub_le_weighted (L := fun _ => U) (P := fun i => |v i t|+|w i t|)
    (U := fun _ => e) hq (fun _ _ => hU) hd (fun _ _ => le_rfl) hvw).trans
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib]
  let h := mul_le_mul_of_nonneg_left (add_le_add hv hw) hU
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h he)
    (by positivity : 0 ≤ 4*q)).trans_eq (by unfold slope; ring)

theorem rate_bound (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ q*U)
    (hv : ∑ i ∈ I, |v i t| ≤ U) :
    |rate I d v t| ≤ slope U * q * U := by
  have hw (i) (hi : i ∈ I) : |v i t - 0| ≤ U := by
    rw [sub_zero]
    exact (Finset.single_le_sum (f := fun j => |v j t|) (fun _ _ => abs_nonneg _) hi).trans hv
  simpa [rate] using rate_diff (w := fun _ _ => 0) hq hU hU hd hv (by simpa using hU) hw

theorem core (hq : 0 ≤ q) (hU : 0 ≤ U) (he : 0 ≤ e)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ q*U)
    (hD : D ∈ Icc 0 T) (hD' : D' ∈ Icc 0 T) (hdur : |D-D'| ≤ e)
    (hf : ContinuousOn (rate I d v) (Icc 0 D)) (hg : ContinuousOn (rate I d w) (Icc 0 D'))
    (hv : ∀ t ∈ Icc 0 D, ∑ i ∈ I, |v i t| ≤ U)
    (hw : ∀ t ∈ Icc 0 D', ∑ i ∈ I, |w i t| ≤ U)
    (hvw : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 D' → ∀ i ∈ I, |v i t-w i t| ≤ e) :
    |loss I d v 0 D-loss I d w 0 D'| ≤ gain U T * q * e := by
  have hs := slope_nonneg U
  refine (compare hD hD' (mul_nonneg (mul_nonneg hs hq) he) hf hg
    (fun t hu ht => rate_diff hq hU he hd (hv t hu) (hw t ht) (hvw t hu ht))
    (fun t hu => rate_bound hq hU hd (hv t hu))
    (fun t ht => rate_bound hq hU hd (hw t ht))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hdur (mul_nonneg (mul_nonneg hs hq) hU),
    show gain U T * q * e = slope U*q*e*T + slope U*q*U*e by unfold gain; ring]

end Kirchhoff.Unified.Stage.Loss
