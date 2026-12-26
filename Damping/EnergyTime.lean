module

public import Damping.EnergyDefs

@[expose] public section

/-!
# Integration of the two differential identities

These calculus lemmas work on arbitrary intervals with one-sided endpoints.
They are applied below to the true energy, the integrated cross term, the
velocity loss and the full high-frequency dissipation. No constant in the
resulting bound depends on the length of the interval.
-/

noncomputable section

open Set MeasureTheory Filter

namespace Damping.Energy

variable {J : Set ℝ} {s t : ℝ} {F H D P Q : ℝ → ℝ}

theorem integrate_derivative (hJ : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hF : ∀ r ∈ J, HasDerivWithinAt F (H r) J r) (hH : ContinuousOn H J) :
    (∫ r in s..t, H r) = F t - F s := by
  have hsub : Icc s t ⊆ J := hJ.out hs ht
  have hc : ContinuousOn F J := fun r hr => (hF r hr).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hc.mono hsub) ?_
    (ContinuousOn.intervalIntegrable_of_Icc hst (hH.mono hsub))
  intro r hr
  exact (hF r (hsub ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hsub)

theorem loss_identity (hJ : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hF : ∀ r ∈ J, HasDerivWithinAt F (-4 * P r) J r) (hP : ContinuousOn P J) :
    F t + 4 * (∫ r in s..t, P r) = F s := by
  have h := integrate_derivative (H := fun r => -4 * P r) hJ hs ht hst hF
    (continuousOn_const.mul hP)
  rw [intervalIntegral.integral_const_mul] at h
  linarith only [h]

theorem loss_bound (hJ : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hF : ∀ r ∈ J, HasDerivWithinAt F (-4 * P r) J r) (hP : ContinuousOn P J)
    (hFt : 0 ≤ F t) (hP₀ : ∀ r ∈ J, 0 ≤ P r) :
    F t ≤ F s ∧ (∫ r in s..t, P r) ≤ F s / 4 := by
  have h := loss_identity hJ hs ht hst hF hP
  have hpos : 0 ≤ ∫ r in s..t, P r :=
    intervalIntegral.integral_nonneg hst (fun r hr => hP₀ r (hJ.out hs ht hr))
  constructor <;> linarith only [h, hpos, hFt]

theorem integrate_full_dissipation
    (hJ : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hF : ∀ r ∈ J, HasDerivWithinAt F (Q r) J r) (hQ : ContinuousOn Q J)
    (hP : ContinuousOn P J) (hD : ContinuousOn D J)
    {C A B : ℝ} (hC : 0 ≤ C)
    (hle : ∀ r ∈ J, D r ≤ C * P r - 2 * Q r)
    (hA : (∫ r in s..t, P r) ≤ A)
    (hBs : |F s| ≤ B) (hBt : |F t| ≤ B) :
    IntervalIntegrable D volume s t ∧ (∫ r in s..t, D r) ≤ C * A + 4 * B := by
  have hsub : Icc s t ⊆ J := hJ.out hs ht
  have hd := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hst (hD.mono hsub)
  have hp := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hst (hP.mono hsub)
  have hq := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hst (hQ.mono hsub)
  refine ⟨hd, ?_⟩
  have h := intervalIntegral.integral_mono_on hst hd
    ((hp.const_mul C).sub (hq.const_mul 2)) (fun r hr => hle r (hsub hr))
  rw [intervalIntegral.integral_sub (hp.const_mul C) (hq.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integrate_derivative hJ hs ht hst hF hQ] at h
  linarith only [h, mul_le_mul_of_nonneg_left hA hC, (abs_le.mp hBs).2, (abs_le.mp hBt).1]

end Damping.Energy
