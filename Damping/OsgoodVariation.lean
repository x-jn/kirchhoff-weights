module

public import Damping.OsgoodBound

@[expose] public section

/-!
# Osgood for the integral of the absolute strain derivative

A continuous strain derivative suffices, including at a closed right
endpoint. The accumulated variation is compared directly by integration.
-/

open Set MeasureTheory

namespace Damping.Osgood

variable {S' W n g : ℝ → ℝ} {J : Set ℝ} {a c L M : ℝ}

/-- Application to the accumulated variation with measurement starting at
zero and the spectral split starting at a possibly later time. -/
theorem bounded_variation
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) (hpos : J ⊆ Ici 0) (ha : a ∈ J)
    (hL : 0 ≤ L) (hS : ContinuousOn S' J)
    (hg : ∀ t ∈ J, a ≤ t → IntervalIntegrable g volume a t ∧ (∫ u in a..t, g u) ≤ M)
    (hdiff : ∀ x ≥ 1, ∀ t ∈ J, a ≤ t →
      L * (∫ u in (0 : ℝ)..t, |S' u|) ≤ c * (W x - W 1) → L * |S' t| ≤ n x * g t) :
    ∃ K : ℝ, ∀ t ∈ J, L * (∫ u in (0 : ℝ)..t, |S' u|) ≤ K := by
  let y (t : ℝ) := L * ∫ u in (0 : ℝ)..t, |S' u|
  let G (t : ℝ) := ∫ u in a..t, g u
  have hi : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      IntervalIntegrable (fun u => |S' u|) volume s t :=
    fun _ hs _ ht hst =>
      (hS.abs.mono (hJ.out hs ht)).intervalIntegrable_of_Icc hst
  have hinc : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → y t - y s = L * ∫ u in s..t, |S' u| := by
    intro s hs t ht hst
    dsimp [y]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi 0 h0 s hs (hpos hs)) (hi s hs t ht hst), mul_add, add_sub_cancel_left]
  have hmono : MonotoneOn y J := by
    intro s hs t ht hst
    apply sub_nonneg.mp
    rw [hinc s hs t ht hst]
    exact mul_nonneg hL (intervalIntegral.integral_nonneg hst (fun _ _ => abs_nonneg _))
  have hya : 0 ≤ y a :=
    mul_nonneg hL (intervalIntegral.integral_nonneg (hpos ha) (fun _ _ => abs_nonneg _))
  obtain ⟨p, N, hp₀, hp, hsum⟩ := hdiv ((y a / n 1 + M) / c)
  refine ⟨max (y a) (c * (W (p N) - W 1)), fun b hb => ?_⟩
  rcases le_total b a with hba | hab
  · exact (hmono hb ha hba).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply le_of_not_gt
  intro hreach
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  have hy : ContinuousOn y (Icc a b) := by
    have h0b : 0 ≤ b := hpos hb
    have hint : IntegrableOn (fun u => |S' u|) (uIcc 0 b) := by
      rw [uIcc_of_le h0b]
      exact (hS.abs.mono (hJ.out h0 hb)).integrableOn_Icc
    have hc' := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le h0b] at hc'
    exact continuousOn_const.mul (hc'.mono (Icc_subset_Icc (hpos ha) le_rfl))
  apply ((div_lt_iff₀' hc).mp hsum).not_ge
  refine lower_sum_le (G := G) hW hn hn₁ hc hab hya hy ?_ ?_ hp₀ hp hreach.le
  · intro t ht
    simpa [G] using (hg t (hsub ht) ht.1).2
  intro x hx s hs t ht hyx
  have hsJ := hsub hs
  have hat := hs.1.trans ht.1
  have htJ := hsub ⟨hat, ht.2⟩
  have hstJ := hJ.out hsJ htJ
  have hgi : IntervalIntegrable g volume s t := by
    apply (hg t htJ hat).1.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le hat]
    exact Icc_subset_Icc hs.1 le_rfl
  have hG : G t - G s = ∫ u in s..t, g u := by
    dsimp [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg s hsJ hs.1).1 hgi,
      add_sub_cancel_left]
  have hnpos := hn₁.trans_le (hn (mem_Ici.mpr le_rfl) hx hx)
  rw [div_le_iff₀' hnpos, hinc s hsJ t htJ ht.1, hG,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht.1 ((hi s hsJ t htJ ht.1).const_mul L)
    (hgi.const_mul _)
  intro u hu
  exact hdiff x hx u (hstJ hu) (hs.1.trans hu.1) ((hmono (hstJ hu) htJ hu.2).trans hyx)

end Damping.Osgood
