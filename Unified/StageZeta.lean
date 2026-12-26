module

public import Unified.StageMultiplier

@[expose] public section

/-!
# The scalar factor in the stability estimate of §5

In the far past it is essential to keep the divisor at the outer end
until after multiplying by the positive exponential. Inside the band
the proof only uses a uniform bound for the exponential. The separate
bounds below allow the initial empty band without a divisor condition.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Weights.Phase Finset Real

variable {T U : ℕ → Op} {d d' g h Δ r : ℕ → ℝ} {v : Plane} {s t j m : ℕ}
    {A B c C D F L N Y Θ : ℝ}

theorem past_scaled_norm (hg : ∀ i, 1 ≤ g i) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hp : Pull (shift T s) g (t-s) v c)
    (hN : 0 ≤ N) (hj : j ≤ t)
    (hband : s ≤ j → N * (B/c) ≤ Y)
    (hA : j < s → ‖travel T j s‖ ≤ A)
    (hD : 0 < D) (hD₁ : j < s → D ≤ divisor g 0 (t-s))
    (hfar : j < s → N * (A * (B/c * D⁻¹)) ≤ Y) :
    N * ‖pastValue T s t v j‖ ≤ Y := by
  rcases le_or_gt s j with h|h
  · rw [past_inside h]
    exact (mul_le_mul_of_nonneg_left (prepared_uniform hg hB hc hb hp
      (Nat.sub_le_sub_right hj s)) hN).trans (hband h)
  · rw [past_outside h.le]
    apply le_trans _ (hfar h)
    refine mul_le_mul_of_nonneg_left (((adjugate _).le_opNorm _).trans ?_) hN
    rw [norm_adjugate]
    exact mul_le_mul (hA h) (prepared_initial hg hB hc hb hp hD (hD₁ h)) (norm_nonneg _)
      ((norm_nonneg _).trans (hA h))

theorem past_scaled_difference (he : ‖v‖ = 1) (hst : s ≤ t)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hb' : ScaledBound (shift U s) h (t-s) B)
    (hp : Pull (shift T s) g (t-s) v c) (hq : Pull (shift U s) h (t-s) v c)
    (hw : ∀ j, 0 ≤ Δ j)
    (hband : ∀ j, s ≤ j → j < t → ‖T j - U j‖ ≤ C * Δ j)
    (hfar : ∀ j < s, ‖T j - U j‖ ≤ F * Δ j)
    (hA : 0 ≤ A) (hT : ProductBound T 0 s A) (hU : ProductBound U 0 s A)
    (hD : 0 < D) (hD₁ : 0 < s → D ≤ divisor g 0 (t-s)) (hD₂ : 0 < s → D ≤ divisor h 0 (t-s))
    (hL : 0 ≤ L) (hN : 0 < N) (hj : j ≤ t)
    (h₀ : s ≤ j → N * displacementCost B c C ≤ L)
    (h₁ : j < s → N * (A * (displacementCost B c C * D⁻¹)) ≤ L)
    (h₂ : j < s → N * ((A^2*F) * (B/c * D⁻¹)) ≤ L) :
    N * ‖pastValue T s t v j - pastValue U s t v j‖ ≤ L * ∑ k ∈ range t, Δ k := by
  apply (le_div_iff₀' hN).mp
  rw [mul_div_right_comm]
  have hL' := div_nonneg hL hN.le
  have hs := shift_change hband
  have hw' : 0 ≤ ∑ k ∈ Ico s t, Δ k := sum_nonneg fun k _ => hw k
  rw [← Nat.Ico_zero_eq_range]
  rcases le_or_gt s j with hsj|hsj
  · rw [past_inside hsj,past_inside hsj]
    exact (prepared_lipschitz he hg hh hB hc hb hb' hp hq hs
      (Nat.sub_le_sub_right hj s)).trans
      (mul_le_mul ((le_div_iff₀' hN).mpr (h₀ hsj))
        (sum_interval_le hw (Nat.zero_le _) le_rfl) hw' hL')
  · rw [past_outside hsj.le,past_outside hsj.le]
    have h₃ := hD₁ (Nat.zero_le j |>.trans_lt hsj)
    have h₄ := hD₂ (Nat.zero_le j |>.trans_lt hsj)
    have hX := prepared_displacement he hg hh hB hc hb hb' hp hq hs (Nat.zero_le _)
      hD (by simpa only [Nat.sub_zero] using h₃) (by simpa only [Nat.sub_zero] using h₄)
    have hY := prepared_initial hh hB hc hb' hq hD h₄
    have hT' := hT.interval (Nat.zero_le j) le_rfl
    have hU' := hU.interval (Nat.zero_le j) le_rfl
    have hP : ‖adjugate (travel T j s)‖ ≤ A := by
      rw [norm_adjugate]
      exact hT'.travel_le hsj.le
    have hPQ : ‖adjugate (travel T j s) - adjugate (travel U j s)‖ ≤
        A^2 * F * ∑ k ∈ Ico j s, Δ k := by
      rw [norm_adjugate_sub]
      exact travel_change hA hT' hU' (fun k _ hk => hfar k hk)
    refine (transported_change hw' (sum_nonneg fun k _ => hw k)
      hP hPQ hX hY ((le_div_iff₀' hN).mpr (h₁ hsj))
      ((le_div_iff₀' hN).mpr (h₂ hsj))).trans (mul_le_mul_of_nonneg_left ?_ hL')
    rw [add_comm,sum_Ico_consecutive Δ hsj.le hst]
    exact sum_interval_le hw (Nat.zero_le _) le_rfl

/-- This includes the outer node itself. -/
theorem past_far_norm (hg : ∀ i, 1 ≤ g i) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (shift T s) g (t-s) B) (hp : Pull (shift T s) g (t-s) v c)
    (hN : 0 ≤ N) (hj : j ≤ s) (hA : ‖travel T j s‖ ≤ A)
    (hD : 0 < D) (hD₁ : D ≤ divisor g 0 (t-s)) :
    N * ‖pastValue T s t v j‖ ≤ N * (A * (B/c * D⁻¹)) := by
  rw [past_outside hj]
  refine mul_le_mul_of_nonneg_left (((adjugate _).le_opNorm _).trans ?_) hN
  rw [norm_adjugate]
  exact mul_le_mul hA (prepared_initial hg hB hc hb hp hD hD₁) (norm_nonneg _)
    ((norm_nonneg _).trans hA)

theorem physical_past_difference (hT : ∀ i, (T i).det = 1) (hU : ∀ i, (U i).det = 1)
    (hst : s ≤ t) (hj : j ≤ t)
    (h : multiplier d t j ≤ N) (h' : multiplier d' t j ≤ N)
    (hy : N * ‖pastValue U s t v j‖ ≤ Y)
    (hdiff : N * ‖pastValue T s t v j - pastValue U s t v j‖ ≤ L * ∑ k ∈ range t, Δ k)
    (hd : ∑ i ∈ Ico j t, |d i - d' i| ≤ Θ * ∑ k ∈ range t, Δ k) :
    ‖zeta T d t (travel T s t) v j - zeta U d' t (travel U s t) v j‖ ≤
      (L + Y * Θ) * ∑ k ∈ range t, Δ k := by
  rw [zeta_past hT _ _ hst hj,zeta_past hU _ _ hst hj,add_mul,mul_assoc Y]
  refine (damped_difference _ _ h h').trans (add_le_add hdiff ?_)
  rw [min_eq_right hj,max_eq_left hj]
  exact mul_le_mul hy hd (sum_nonneg fun _ _ => abs_nonneg _)
    ((mul_nonneg ((multiplier_pos ..).le.trans h) (norm_nonneg _)).trans hy)

theorem physical_future_difference (hT : ∀ i, (T i).det = 1) (hU : ∀ i, (U i).det = 1)
    (hst : s ≤ t) (hj : s ≤ j)
    (h : ∀ i ∈ Ico s j, 0 ≤ d i) (h' : ∀ i ∈ Ico s j, 0 ≤ d' i)
    (hy : ‖futureValue U s t v j‖ ≤ Y)
    (hdiff : ‖futureValue T s t v j - futureValue U s t v j‖ ≤
      L * ((∑ k ∈ Ico s t, Δ k) + ∑ k ∈ Ico s j, r k * Δ k))
    (hΔ : ∀ k, 0 ≤ Δ k) (hΘ : 0 ≤ Θ)
    (hd : ∑ i ∈ Ico s j, |d i - d' i| ≤ Θ * ∑ k ∈ Ico s j, r k * Δ k) :
    ‖zeta T d s (adjugate (travel T s t)) v j -
     zeta U d' s (adjugate (travel U s t)) v j‖ ≤
      (L + Y * Θ) * ((∑ k ∈ Ico s t, Δ k) + ∑ k ∈ Ico s j, r k * Δ k) := by
  rw [zeta_future hT _ _ hst hj,zeta_future hU _ _ hst hj,add_mul,mul_assoc Y]
  refine (damped_difference _ _ (multiplier_le_one hj h) (multiplier_le_one hj h')).trans ?_
  rw [one_mul,one_mul,min_eq_left hj,max_eq_right hj]
  exact add_le_add hdiff (mul_le_mul hy (hd.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sum_nonneg fun k _ => hΔ k)) hΘ))
    (sum_nonneg fun _ _ => abs_nonneg _) ((norm_nonneg _).trans hy))

end Kirchhoff.Unified.Stage.Passive
