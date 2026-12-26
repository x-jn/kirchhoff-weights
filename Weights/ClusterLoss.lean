module

public import Weights.ClusterMoments

@[expose] public section

/-!
# Corrections to the damping loss on a spectral cluster

The damping can have either sign off the true spectral support. Its
weighted second moment is nonnegative if the damping is nonnegative
almost everywhere. The error estimate separates the oscillation of
that weight from the deviation of the velocity.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def weightedMoment (d : C(Ω,ℝ)) (s : ℝ) (f : C(Ω,ℝ)) : ℝ :=
  average ν (d * (ContinuousMap.const Ω s + f)^2)

theorem weightedMoment_integral (d : C(Ω,ℝ)) (s : ℝ) (f : C(Ω,ℝ)) :
    weightedMoment ν d s f = ∫ ω, d ω * (s + f ω)^2 ∂ν := by
  rw [weightedMoment, average_apply]
  simp

theorem weightedMoment_nonneg {d : C(Ω,ℝ)} (hd : ∀ᵐ ω ∂ν, 0 ≤ d ω) (s : ℝ) (f : C(Ω,ℝ)) :
    0 ≤ weightedMoment ν d s f := by
  rw [weightedMoment_integral]
  exact integral_nonneg_of_ae (hd.mono fun _ hh => mul_nonneg hh (sq_nonneg _))

def correction (d : C(Ω,ℝ)) (δ s : ℝ) (f : C(Ω,ℝ)) : ℝ :=
  weightedMoment ν d s f - δ*s^2

private def remainder (d : C(Ω,ℝ)) (δ s : ℝ) (f : C(Ω,ℝ)) : C(Ω,ℝ) :=
  d * (ContinuousMap.const Ω s + f)^2 - ContinuousMap.const Ω (δ*s^2)

private theorem correction_average (d : C(Ω,ℝ)) (δ s : ℝ) (f : C(Ω,ℝ)) :
    correction ν d δ s f = average ν (remainder d δ s f) := by
  unfold correction weightedMoment remainder
  rw [map_sub]
  congr 1
  change δ*s^2 = ∫ _ : Ω, δ*s^2 ∂ν
  simp

private theorem scalar_correction {d δ s t f g D b F G H : ℝ}
    (hd : |d| ≤ D) (hb : |d-δ| ≤ b)
    (hf : |f| ≤ F) (hg : |g| ≤ G) (hh : |f-g| ≤ H) :
    |(d*(s+f)^2 - δ*s^2) - (d*(t+g)^2 - δ*t^2)| ≤
      b * (|s| + |t|) * |s-t| +
      D * (2 * F * |s-t| + (2 * |t| + F + G) * H) := by
  have hD := (abs_nonneg _).trans hd
  have hb0 := (abs_nonneg _).trans hb
  have hF := (abs_nonneg _).trans hf
  have hG := (abs_nonneg _).trans hg
  have he : (d*(s+f)^2 - δ*s^2) - (d*(t+g)^2 - δ*t^2) =
      (d-δ)*(s+t)*(s-t) + d*(2*f*(s-t) + (2*t+f+g)*(f-g)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb (abs_add_le _ _) (abs_nonneg _) hb0) (abs_nonneg _)
  · rw [abs_mul]
    refine mul_le_mul hd ?_ (abs_nonneg _) hD
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf zero_le_two) (abs_nonneg _)
    · rw [abs_mul]
      refine mul_le_mul ?_ hh (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ hg)
      refine (abs_add_le _ _).trans (add_le_add ?_ hf)
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem correction_change {d : C(Ω,ℝ)} {δ D b : ℝ}
    (hd : ∀ ω, |d ω| ≤ D) (hb : ∀ ω, |d ω - δ| ≤ b)
    (hD : 0 ≤ D) (hb0 : 0 ≤ b)
    (s t : ℝ) (f g : C(Ω,ℝ)) :
    |correction ν d δ s f - correction ν d δ t g| ≤
      b * (|s| + |t|) * |s-t| +
      D * (2 * ‖f‖ * |s-t| + (2 * |t| + ‖f‖ + ‖g‖) * ‖f-g‖) := by
  rw [correction_average, correction_average]
  refine (average_sub_bound _ _ _).trans ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro ω
  have hf : |f ω| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm ω
  have hg : |g ω| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm ω
  have hh : |f ω - g ω| ≤ ‖f-g‖ := by rw [← Real.norm_eq_abs]; exact (f-g).norm_coe_le_norm ω
  rw [Real.norm_eq_abs]
  simpa only [remainder, sub_apply, mul_apply,
    add_apply, ContinuousMap.const_apply, pow_apply]
    using scalar_correction (s := s) (t := t) (hd ω) (hb ω) hf hg hh

theorem correction_bound {d : C(Ω,ℝ)} {δ D b : ℝ}
    (hd : ∀ ω, |d ω| ≤ D) (hb : ∀ ω, |d ω - δ| ≤ b)
    (hD : 0 ≤ D) (hb0 : 0 ≤ b)
    (s : ℝ) (f : C(Ω,ℝ)) :
    |correction ν d δ s f| ≤
      b * s^2 + D * (2 * |s| + ‖f‖) * ‖f‖ := by
  have h0 : correction ν d δ 0 0 = 0 := by
    rw [correction, weightedMoment_integral]
    simp
  have h := correction_change ν hd hb hD hb0 0 s 0 f
  rw [h0, zero_sub, abs_neg, abs_zero, zero_add, zero_sub, abs_neg,
    norm_zero, zero_sub, norm_neg, mul_zero, zero_mul, zero_add, add_zero,
    mul_assoc b, ← sq, sq_abs, ← mul_assoc D] at h
  exact h

end Kirchhoff.Weights.Cluster
