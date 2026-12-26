module

public import Damping.Arcs

@[expose] public section

/-!
# Loss of energy at moving arrival times

The two time intervals may differ. Separate the same-time comparison from
the extra interval, using a joint time window. For an active label one may
take Lᵢ = 1 and for a passive label Lᵢ = λₗ. The small parameter r in the
bounds is Υⱼ / λⱼ.
-/

noncomputable section

namespace Damping.Arcs

open Set MeasureTheory

variable {ι : Type*} {I : Finset ι} {β : ℝ} {ρ d : ι → ℝ}
  {x v y w : ι → ℝ → ℝ} {t r M N T D D' : ℝ}

theorem rate_le_weighted {L P : ι → ℝ} (hr : 0 ≤ r)
    (hL : ∀ i ∈ I, 0 ≤ L i) (hd : ∀ i ∈ I, d i ≤ r * L i)
    (hv : ∀ i ∈ I, |v i t| ≤ P i) :
    rate I d v t ≤ 4 * r * ∑ i ∈ I, L i * P i ^ 2 := by
  unfold rate
  conv_rhs => rw [mul_assoc 4 r, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
  intro i hi
  calc
    d i * v i t ^ 2 ≤ (r * L i) * P i ^ 2 := by
      apply mul_le_mul (hd i hi) _ (sq_nonneg _) (mul_nonneg hr (hL i hi))
      rw [← sq_abs (v i t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i hi) 2
    _ = _ := mul_assoc _ _ _

theorem rate_sub_le_weighted {L P U : ι → ℝ} (hr : 0 ≤ r)
    (hL : ∀ i ∈ I, 0 ≤ L i) (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ r * L i)
    (hv : ∀ i ∈ I, |v i t| + |w i t| ≤ P i)
    (hvw : ∀ i ∈ I, |v i t - w i t| ≤ U i) :
    |rate I d v t - rate I d w t| ≤ 4 * r * ∑ i ∈ I, L i * P i * U i := by
  unfold rate
  rw [← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num),
    ← Finset.sum_sub_distrib, mul_assoc 4 r, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ?_)) (by norm_num)
  intro i hi
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_nonneg (hd i hi).1, abs_mul]
  calc
    _ ≤ (r * L i) * (P i * U i) := by
      exact mul_le_mul (hd i hi).2
        (mul_le_mul ((abs_add_le _ _).trans (hv i hi)) (hvw i hi)
          (abs_nonneg _) ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hv i hi)))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hr (hL i hi))
    _ = _ := by ring

/-- Input bounds contain the initial difference and the forcing proportional
to the frequency. Only one additional power of Lᵢ enters the second sum. -/
theorem rate_sub_le_of_variation {L P U : ι → ℝ} {K Δ : ℝ}
    (hr : 0 ≤ r) (hL : ∀ i ∈ I, 0 ≤ L i)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ r * L i)
    (hv : ∀ i ∈ I, |v i t| + |w i t| ≤ K * P i)
    (hvw : ∀ i ∈ I, |v i t - w i t| ≤ K * (U i + L i * P i * Δ)) :
    |rate I d v t - rate I d w t| ≤
      4 * r * K ^ 2 * ((∑ i ∈ I, L i * P i * U i) +
        (∑ i ∈ I, L i ^ 2 * P i ^ 2) * Δ) := by
  refine (rate_sub_le_weighted (P := fun i => K * P i)
    (U := fun i => K * (U i + L i * P i * Δ)) hr hL hd hv hvw).trans_eq ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Comparison of two interval integrals on a common time window, including
the movement of the right endpoint. No ordering of D and D' is required. -/
theorem integral_sub_le_moving {f g : ℝ → ℝ}
    (hD : D ∈ Icc 0 T) (hD' : D' ∈ Icc 0 T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hdiff : ∀ t ∈ Icc 0 T, |f t - g t| ≤ N) (hM : ∀ t ∈ Icc 0 T, |g t| ≤ M) :
    |(∫ t in (0:ℝ)..D, f t) - ∫ t in (0:ℝ)..D', g t| ≤ N * D + M * |D - D'| := by
  have hsub : Icc (0:ℝ) D ⊆ Icc 0 T := Icc_subset_Icc_right hD.2
  have hfD := (hf.mono hsub).intervalIntegrable_of_Icc (μ := volume) hD.1
  have hgD := (hg.mono hsub).intervalIntegrable_of_Icc (μ := volume) hD.1
  have hgD' := (hg.mono (Icc_subset_Icc_right hD'.2)).intervalIntegrable_of_Icc
    (μ := volume) hD'.1
  have hsmall : |∫ t in (0:ℝ)..D, f t - g t| ≤ N * D := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := D)
      (C := N) (f := fun t => f t - g t) (by
        intro u hu
        rw [uIoc_of_le hD.1] at hu
        exact (Real.norm_eq_abs _).trans_le (hdiff u (hsub (Ioc_subset_Icc_self hu))))
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hD.1] using hn
  have htail : |∫ t in D'..D, g t| ≤ M * |D - D'| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    refine (Real.norm_eq_abs _).trans_le (hM u ?_)
    exact ⟨(le_min hD'.1 hD.1).trans hu.1.le, hu.2.trans (max_le hD'.2 hD.2)⟩
  rw [intervalIntegral.integral_sub hfD hgD] at hsmall
  rw [← intervalIntegral.integral_interval_sub_left hgD hgD'] at htail
  exact (abs_sub_le _ (∫ t in (0:ℝ)..D, g t) _).trans (add_le_add hsmall htail)

/-- With uniform bounds on the scaled rates, both the integrated change
and the error due to the moving duration carry the factor r. -/
theorem IsArc.loss_sub_le (h : IsArc I β ρ d x v (Icc 0 T))
    (h' : IsArc I β ρ d y w (Icc 0 T))
    (hD : D ∈ Icc 0 T) (hD' : D' ∈ Icc 0 T)
    (hdiff : ∀ t ∈ Icc 0 T, |rate I d v t - rate I d w t| ≤ N * r)
    (hM : ∀ t ∈ Icc 0 T, |rate I d w t| ≤ M * r) :
    |loss I d v 0 D - loss I d w 0 D'| ≤ r * (N * D + M * |D - D'|) := by
  refine (integral_sub_le_moving hD hD' h.rate_continuousOn h'.rate_continuousOn
    hdiff hM).trans_eq ?_
  ring

end Damping.Arcs
