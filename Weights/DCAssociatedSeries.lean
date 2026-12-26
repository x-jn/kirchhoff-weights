module

public import Weights.DCAssociated
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive logarithmic increments

The supremum for a logarithmically convex sequence is a finite sum at
every positive argument. No assumption is made that the first quotient
is at least one.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter

variable {M : ℕ → ℝ} {t : ℝ}

/-- Successive quotients, indexed from zero. -/
def dcRatio (M : ℕ → ℝ) (k : ℕ) : ℝ := M (k+1) / M k

theorem dcRatio_pos (hp : ∀ k, 0 < M k) (k : ℕ) : 0 < dcRatio M k :=
  div_pos (hp _) (hp _)

theorem dcRatio_monotone (hp : ∀ k, 0 < M k)
    (hc : ∀ k, M (k+1)^2 ≤ M k * M (k+2)) : Monotone (dcRatio M) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  exact (div_le_div_iff₀ (hp k) (hp (k+1))).mpr
    (by simpa only [pow_two, mul_comm (M k)] using hc k)

/-- The quotients exceed every positive threshold, by root growth. -/
theorem exists_dcRatio_gt (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) : ∃ k, t < dcRatio M k := by
  by_contra hn
  have bound (k : ℕ) : M k ≤ t^k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hle : dcRatio M k ≤ t := le_of_not_gt (fun h => hn ⟨k,h⟩)
      rw [pow_succ']
      exact ((div_le_iff₀ (hp k)).mp hle).trans (mul_le_mul_of_nonneg_left ih ht.le)
  obtain ⟨k,hk,hk₀⟩ := ((hg.eventually (eventually_gt_atTop t)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have he := pow_lt_pow_left₀ hk ht.le hk₀.ne'
  rw [one_div, Real.rpow_inv_natCast_pow (hp k).le hk₀.ne'] at he
  exact he.not_ge (bound k)

/-- The logarithms of the quotients telescope. -/
theorem sum_log_dcRatio (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (ht : 0 < t) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log (t / dcRatio M k) = Real.log (t^n / M n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Real.log_div (pow_pos ht n).ne' (hp n).ne',
      Real.log_div ht.ne' (dcRatio_pos hp n).ne', dcRatio,
      Real.log_div (hp (n+1)).ne' (hp n).ne',
      Real.log_div (pow_pos ht (n+1)).ne' (hp (n+1)).ne', pow_succ,
      Real.log_mul (pow_pos ht n).ne' ht.ne']
    ring

/-- Exact sum of the positive logarithmic increments. -/
theorem hasSum_log_dcRatio (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hc : ∀ k, M (k+1)^2 ≤ M k * M (k+2))
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) :
    HasSum (fun k => max 0 (Real.log (t / dcRatio M k))) (psi M t) := by
  classical
  have he := exists_dcRatio_gt h0 hp hg ht
  let N := Nat.find he
  let g (k : ℕ) := max 0 (Real.log (t / dcRatio M k))
  have hzero (k : ℕ) (hk : k ∉ Finset.range N) : g k = 0 := by
    have hN : N ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have htk : t ≤ dcRatio M k := (Nat.find_spec he).le.trans (dcRatio_monotone hp hc hN)
    exact max_eq_left (Real.log_nonpos (div_pos ht (dcRatio_pos hp k)).le
      ((div_le_one (dcRatio_pos hp k)).mpr htk))
  have hs : Summable g := summable_of_ne_finset_zero hzero
  have heq : psi M t = ∑' k, g k := by
    apply le_antisymm
    · refine psi_le (fun n => ?_)
      rw [← sum_log_dcRatio h0 hp ht n]
      exact (Finset.sum_le_sum fun k _ => le_max_right 0 (Real.log (t / dcRatio M k))).trans
        (hs.sum_le_tsum _ (fun k _ => le_max_left _ _))
    · rw [tsum_eq_sum hzero]
      refine le_trans ?_ (log_le_psi hp hg ht N)
      rw [← sum_log_dcRatio h0 hp ht N]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkt : dcRatio M k ≤ t :=
        le_of_not_gt (Nat.find_min he (Finset.mem_range.mp hk))
      exact (max_eq_right (Real.log_nonneg ((one_le_div (dcRatio_pos hp k)).mpr hkt))).le
  rw [heq]
  exact hs.hasSum

/-- The plateau below the first quotient is essential for integration at zero. -/
theorem psi_eq_zero_of_le_dcRatio (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hc : ∀ k, M (k+1)^2 ≤ M k * M (k+2))
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) (hle : t ≤ dcRatio M 0) :
    psi M t = 0 := by
  apply le_antisymm _ (psi_nonneg h0 hp hg ht)
  refine psi_le (fun n => ?_)
  rw [← sum_log_dcRatio h0 hp ht n]
  refine Finset.sum_nonpos (fun k _ => Real.log_nonpos (div_pos ht (dcRatio_pos hp k)).le ?_)
  exact (div_le_one (dcRatio_pos hp k)).mpr (hle.trans (dcRatio_monotone hp hc (Nat.zero_le k)))

end Kirchhoff.Weights
