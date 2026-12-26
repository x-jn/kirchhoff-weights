module

public import Weights.ClusterNarrow

@[expose] public section

/-!
# Weighted comparison for a new edge

The inverse frequency scale `ρ` and the stage weights `w` are kept
distinct. The weights can include damping. Quantitative estimates
below hold for either reading at the old middle. We allow moments of
the discrepancy up to the square of the frequency scale.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Finset

/-- The four elementary clock bounds used for the Grönwall comparison.
They contain no information about solutions or deviations. -/
structure Budget (a C : ℝ) (ρ w : ℕ → ℝ) (start N : ℕ) : Prop where
  growth : 1 < a
  size : ∀ i < N, 0 ≤ ρ i
  pos : ∀ i ≤ N, 0 < w i
  small : cost N (fun i => C * ρ i) ≤ 1
  compare : ∀ i j, i ≤ j → j ≤ N → w i ≤ a^2 * w j
  edge : ∀ i < N, start ≤ i → ρ i ≤ w i

variable {a R C r u : ℝ} {ρ W e : ℕ → ℝ} {start N n : ℕ}

theorem Budget.small_cost (hc : Budget a C ρ W start N) (hC : 1 ≤ C) (hs : n ≤ N) :
    cost n (fun i => C * ρ i) ≤ 1 := by
  refine le_trans ?_ hc.small
  exact sum_le_sum_of_subset_of_nonneg (range_mono hs)
    (fun i hi _ => mul_nonneg (zero_le_one.trans hC) (hc.size _ (mem_range.mp hi)))

theorem Budget.profile_cost (hc : Budget a C ρ W start N) (hC : 1 ≤ C)
    (hs : n ≤ N) (he : ∀ i < n, 0 ≤ e i) (heold : ∀ i < n, i < start → e i = 0)
    (hes : cost n e ≤ C) :
    ∑ i ∈ range n, ρ i * (C * W i + e i) ≤ 2 * C * (a^2 * W n) := by
  have hw : 0 ≤ a^2 * W n := mul_nonneg (sq_nonneg _) (hc.pos _ hs).le
  have hcn := zero_le_one.trans hC
  have hp : ∑ i ∈ range n, ρ i * (C * W i) ≤ C * (a^2 * W n) := by
    calc
      _ = ∑ i ∈ range n, C * ρ i * W i := by
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i ∈ range n, C * ρ i * (a^2 * W n) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (hc.compare i n hi'.le hs)
          (mul_nonneg hcn (hc.size _ (hi'.trans_le hs)))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((hc.small_cost hC hs).trans hC) hw
  have hq : ∑ i ∈ range n, ρ i * e i ≤ C * (a^2 * W n) := by
    calc
      _ ≤ ∑ i ∈ range n, e i * (a^2 * W n) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rcases lt_or_ge i start with h | h
        · simp [heold i hi' h]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          ((hc.edge i (hi'.trans_le hs) h).trans (hc.compare i n hi'.le hs)) (he i hi')
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hes hw
  simp only [mul_add, sum_add_distrib]
  linarith

/-- Three powers are available even after reserving half the Gaussian
exponent to pay for a discarded reference cluster. -/
theorem tolerance_poly (hr : 14 ≤ r) (hu : u ≤ r^2) :
    u * tolerance r ≤ r⁻¹ * exp (-(r^2)/4) := by
  have hr0 : 0 < r := by linarith
  have h3 : r^3 ≤ exp (r^2/4) := by
    have h := pow_le_pow_left₀ hr0.le (by linarith [Real.add_one_le_exp r] : r ≤ exp r) 3
    rw [← Real.exp_natCast_mul] at h
    refine h.trans (exp_le_exp.mpr ?_)
    norm_num
    nlinarith
  have h1 : r^2 * exp (-(r^2)/4) ≤ r⁻¹ := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      ← div_eq_inv_mul, le_div_iff₀ hr0]
    simpa only [pow_succ] using h3
  have h2 : tolerance r = exp (-(r^2)/4) * exp (-(r^2)/4) := by
    rw [tolerance, ← exp_add]
    congr 1
    ring
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans h1) (exp_pos _).le

theorem tolerance_scale (hr : 14 ≤ r) (hu : u ≤ r^2) :
    u * tolerance r ≤ r⁻¹ := by
  refine (tolerance_poly hr hu).trans ?_
  exact mul_le_of_le_one_right (inv_nonneg.mpr (by linarith))
    (exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K K' : Kernel E} {z w : E} {σ : Param}

/-- Per-cluster comparison with a genuine reference history. -/
theorem hbox_kept (hc : Budget a C ρ W start N)
    (hs : n ≤ N) (hC : 1 ≤ C) (hr : 14*C ≤ r) (hu : 0 ≤ u ∧ u ≤ r^2)
    (he : ∀ i < n, 0 ≤ e i) (heold : ∀ i < n, i < start → e i = 0)
    (hes : cost n e ≤ C) (hK : Regular K) (hK' : Regular K')
    (ha : Controls n K (fun i => C * ρ i)) (ha' : Controls n K' (fun i => C * ρ i))
    (hd : Controls n (K-K') (fun i => C * ρ i * (C * W i + e i)))
    (hσ : ‖σ‖ + 2 ≤ C * r) (hw : ‖w‖ ≤ C) (hz : ‖z-w‖ ≤ C * W 0) :
    u * ‖deviations hK σ r z n - deviations hK' σ r w n‖ ≤
      r⁻¹ * (3 * C * a^2 * W n) := by
  have hcn := zero_le_one.trans hC
  have hρ (i : ℕ) (hi : i < n) : 0 ≤ ρ i := hc.size _ (hi.trans_le hs)
  have hΔ (i : ℕ) (hi : i < n) : 0 ≤ C * W i + e i :=
    add_nonneg (mul_nonneg hcn (hc.pos _ (hi.le.trans hs)).le) (he i hi)
  have hx := hdiff_sup hK hK' ha ha' ρ _ hd hρ hΔ (hc.small_cost hC hs)
    hC hr hσ hw (z := z)
  have hwt := hz.trans
    (mul_le_mul_of_nonneg_left (hc.compare 0 n (Nat.zero_le n) hs) hcn)
  have hp := hc.profile_cost hC hs he heold hes
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (add_le_add hwt hp) (tolerance_pos _).le)
  refine (mul_le_mul_of_nonneg_left hx' hu.1).trans ?_
  rw [← mul_assoc]
  have hh := hc.pos n hs
  exact (mul_le_mul_of_nonneg_right (tolerance_scale (by linarith : 14 ≤ r) hu.2)
    (by positivity : 0 ≤ C * (a ^ 2 * W n) + 2 * C * (a ^ 2 * W n))).trans
    (le_of_eq (by ring))

/-- At an omitted label one part of the Gaussian controls the floor of
the stage weight. The other part controls both polynomial moments and
the summation over labels. -/
theorem hbox_omitted (hc : Budget a C ρ W start N)
    (hs : n ≤ N) (hC : 1 ≤ C) (hr : 14*C ≤ r) (hu : 0 ≤ u ∧ u ≤ r^2)
    (hl : exp (-(r^2)/4) ≤ W n) (hK : Regular K)
    (ha : Controls n K (fun i => C * ρ i))
    (hσ : ‖σ‖ + 2 ≤ C * r) (hz : ‖z‖ ≤ C) :
    u * ‖deviations hK σ r z n‖ ≤ r⁻¹ * (3 * C * a^2 * W n) := by
  have h := hsmall_sup hK ha (hc.small_cost hC hs) hC hr hσ hz
  refine (mul_le_mul_of_nonneg_left h hu.1).trans ?_
  refine (tolerance_poly (by linarith : 14 ≤ r) hu.2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
  exact hl.trans (le_mul_of_one_le_left (hc.pos _ hs).le
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 3 * C) (one_le_pow₀ hc.growth.le)))

end Kirchhoff.Weights.Cluster
