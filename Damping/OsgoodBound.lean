module

public import Damping.Osgood

@[expose] public section

/-!
# Osgood's estimate without a generalised inverse

The proof follows the values of the weight along a finite ordered partition.
An initial excess is carried at the cost of the smallest denominator. This
allows the estimate to start at positive time without changing the weight.
-/

open Set MeasureTheory

namespace Damping.Osgood

variable {W n y G : ℝ → ℝ} {J : Set ℝ} {a b c M : ℝ}

/-- If the endpoint level is reached, its lower sum is paid for by the initial
value and the available budget. The function `G` need not be continuous. -/
theorem lower_sum_le
    (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hab : a ≤ b) (hya : 0 ≤ y a) (hy : ContinuousOn y (Icc a b))
    (hG : ∀ t ∈ Icc a b, G t - G a ≤ M)
    (hinc : ∀ x ≥ 1, ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      y t ≤ c * (W x - W 1) → (y t - y s) / n x ≤ G t - G s)
    {p : ℕ → ℝ} {N : ℕ} (hp₀ : p 0 = 1) (hp : Monotone p)
    (hreach : c * (W (p N) - W 1) ≤ y b) :
    c * (∑ i ∈ Finset.range N, (W (p (i+1)) - W (p i)) / n (p (i+1))) ≤
      y a / n 1 + M := by
  let z (i : ℕ) := c * (W (p i) - W 1)
  have hp₁ : ∀ k, 1 ≤ p k := fun k => hp₀ ▸ hp (Nat.zero_le k)
  have hz : Monotone z := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (hW (hp₁ i) (hp₁ j) (hp hij)) le_rfl) hc.le
  have hsteps (k : ℕ) (hk : k ≤ N) :
      ∃ t ∈ Icc a b, z k ≤ y t ∧
        c * (∑ i ∈ Finset.range k, (W (p (i+1)) - W (p i)) / n (p (i+1))) +
          (y t - z k) / n 1 ≤ y a / n 1 + (G t - G a) := by
    induction k with
    | zero =>
      refine ⟨a, left_mem_Icc.mpr hab, ?_, ?_⟩
      · simpa [z, hp₀] using hya
      · simp [z, hp₀]
    | succ k ih =>
      obtain ⟨s, hs, hzs, hcost⟩ := ih (Nat.le_of_succ_le hk)
      have hden : n 1 ≤ n (p (k+1)) := hn (mem_Ici.mpr le_rfl) (hp₁ _) (hp₁ _)
      have hstep : c * ((W (p (k+1)) - W (p k)) / n (p (k+1))) =
          (z (k+1) - z k) / n (p (k+1)) := by
        rw [← mul_div_assoc]
        dsimp [z]
        rw [← mul_sub, sub_sub_sub_cancel_right]
      rw [Finset.sum_range_succ, mul_add, hstep]
      rcases le_total (z (k+1)) (y s) with h | h
      · refine ⟨s, hs, h, ?_⟩
        have hle := div_le_div_of_nonneg_left
          (sub_nonneg.mpr (hz (Nat.le_succ k))) hn₁ hden
        have heq : (z (k+1) - z k) / n 1 + (y s - z (k+1)) / n 1 = (y s - z k) / n 1 := by
          rw [← add_div, add_comm, sub_add_sub_cancel]
        linarith only [hcost, hle, heq]
      · obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc hs.2
          (hy.mono (Icc_subset_Icc hs.1 le_rfl)) (show z (k+1) ∈ Icc (y s) (y b) from
            ⟨h, (hz hk).trans hreach⟩)
        refine ⟨t, ⟨hs.1.trans ht.1, ht.2⟩, hyt.ge, ?_⟩
        have hinc' := hinc _ (hp₁ (k+1)) s hs t ht hyt.le
        have hle := div_le_div_of_nonneg_left (sub_nonneg.mpr hzs) hn₁ hden
        have heq : (y t - y s) / n (p (k+1)) + (y s - z k) / n (p (k+1)) =
            (z (k+1) - z k) / n (p (k+1)) := by
          rw [← add_div, sub_add_sub_cancel, hyt]
        rw [hyt, sub_self, zero_div, add_zero]
        linarith only [hcost, hinc', hle, heq]
  obtain ⟨t, ht, hzt, hsum⟩ := hsteps N le_rfl
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hzt) hn₁.le)).trans
    (hsum.trans (add_le_add_right (hG t ht) _))

/-- An upper bound on increments below each cutoff and unbounded lower
Stieltjes sums force boundedness, on either a finite or an infinite interval. -/
theorem bounded_of_increment
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hya : 0 ≤ y a) (hy : ContinuousOn y J)
    (hG : ∀ t ∈ J, a ≤ t → G t - G a ≤ M)
    (hinc : ∀ x ≥ 1, ∀ s ∈ J, ∀ t ∈ J, a ≤ s → s ≤ t →
      y t ≤ c * (W x - W 1) → (y t - y s) / n x ≤ G t - G s) :
    ∃ B : ℝ, ∀ t ∈ J, a ≤ t → y t ≤ B := by
  obtain ⟨p, N, hp₀, hp, hsum⟩ := hdiv ((y a / n 1 + M) / c)
  refine ⟨c * (W (p N) - W 1), fun b hb hab => ?_⟩
  apply le_of_not_gt
  intro hreach
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  have hl := lower_sum_le (G := G) (M := M) hW hn hn₁ hc hab hya (hy.mono hsub)
    (fun t ht => hG t (hsub ht) ht.1)
    (fun x hx s hs t ht => hinc x hx s (hsub hs) t (hsub ⟨hs.1.trans ht.1, ht.2⟩) hs.1 ht.1)
    hp₀ hp hreach.le
  exact ((div_lt_iff₀' hc).mp hsum).not_ge hl

variable {dy g : ℝ → ℝ}

/-- Differential form, with a bound only on the forward integrals of the
control function. It suffices for `g` to be locally integrable on the interval.
The derivative at the initial point is not used. -/
theorem bounded_of_deriv_on
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hya : 0 ≤ y a) (hy : MonotoneOn y J)
    (hcont : ContinuousOn y J)
    (hdy : ∀ t ∈ J, a < t → HasDerivAt y (dy t) t)
    (hint : ∀ t ∈ J, a ≤ t → IntervalIntegrable dy volume a t)
    (hg : ∀ t ∈ J, a ≤ t → IntervalIntegrable g volume a t ∧ (∫ u in a..t, g u) ≤ M)
    (hdiff : ∀ x ≥ 1, ∀ t ∈ J, a ≤ t → y t ≤ c * (W x - W 1) → dy t ≤ n x * g t) :
    ∃ B : ℝ, ∀ t ∈ J, a ≤ t → y t ≤ B := by
  let F (t : ℝ) := ∫ u in a..t, g u
  apply bounded_of_increment (G := F) (M := M) hdiv hW hn hn₁ hc hJ ha hya hcont
  · intro t ht hat
    simpa [F] using (hg t ht hat).2
  intro x hx s hs t ht has hst hyx
  have hat := has.trans hst
  have hst' : Icc s t ⊆ J := hJ.out hs ht
  have hsub : uIcc s t ⊆ uIcc a t := by
    rw [uIcc_of_le hst, uIcc_of_le hat]
    exact Icc_subset_Icc has le_rfl
  have hdy' := (hint t ht hat).mono_set hsub
  have hg' := (hg t ht hat).1.mono_set hsub
  have hpos : 0 < n x := hn₁.trans_le (hn (mem_Ici.mpr le_rfl) hx hx)
  rw [div_le_iff₀' hpos]
  have hFTC : (∫ u in s..t, dy u) = y t - y s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hcont.mono hst')
      (fun u hu => hdy u (hst' ⟨hu.1.le, hu.2.le⟩) (has.trans_lt hu.1)) hdy'
  have hG : F t - F s = ∫ u in s..t, g u := by
    dsimp [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg s hs has).1 hg',
      add_sub_cancel_left]
  rw [← hFTC, hG, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hst hdy' (hg'.const_mul _)
  intro u hu
  exact hdiff x hx u (hst' hu) (has.trans hu.1) ((hy (hst' hu) ht hu.2).trans hyx)

/-- The standard `C¹` version of the differential Osgood estimate. -/
theorem bounded_of_deriv
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hya : 0 ≤ y a) (hy : MonotoneOn y J)
    (hdy : ∀ t ∈ J, HasDerivAt y (dy t) t) (hcont : ContinuousOn dy J)
    (hg : ∀ t ∈ J, a ≤ t → IntervalIntegrable g volume a t ∧ (∫ u in a..t, g u) ≤ M)
    (hdiff : ∀ x ≥ 1, ∀ t ∈ J, a ≤ t → y t ≤ c * (W x - W 1) → dy t ≤ n x * g t) :
    ∃ B : ℝ, ∀ t ∈ J, a ≤ t → y t ≤ B :=
  bounded_of_deriv_on hdiv hW hn hn₁ hc hJ ha hya hy
    (fun t ht => (hdy t ht).continuousAt.continuousWithinAt) (fun t ht _ => hdy t ht)
    (fun _ ht hat => ContinuousOn.intervalIntegrable_of_Icc hat (hcont.mono (hJ.out ha ht)))
    hg hdiff

end Damping.Osgood
