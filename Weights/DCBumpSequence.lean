module

public import Weights.DCBumpAverage
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The smooth limit of successive averages

The total radius is finite. Each derivative from order zero through order
`n` has a fixed bound after step `n`, even if the radii are irregular.
-/

noncomputable section

namespace Kirchhoff.Weights.DCBump

open Filter
open scoped Topology ContDiff

def seq (a : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => avg (a n) (seq a f n)

variable {a L : ℕ → ℝ} {f : ℝ → ℝ}

theorem seq_contDiff (hf : Continuous f) (a : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ n (seq a f n) := by
  induction n with
  | zero => simpa [seq] using hf
  | succ n ih => exact avg_contDiff ih (a n)

theorem seq_bound (hf : Continuous f) (ha : ∀ n, 0 < a n)
    (h₀ : ∀ x, |f x| ≤ L 0) (hL : ∀ n, L n / a n ≤ L (n+1))
    (n p : ℕ) (hp : p ≤ n) (x : ℝ) :
    |iteratedDeriv p (seq a f n) x| ≤ L p := by
  induction n generalizing p x with
  | zero =>
    have : p = 0 := by omega
    simpa [this, seq] using h₀ x
  | succ n ih =>
    rw [seq]
    rcases eq_or_lt_of_le hp with rfl | h
    · exact (top_bound_avg (seq_contDiff hf a n) (ha n) (ih n le_rfl) x).trans (hL n)
    · rw [iteratedDeriv_avg (seq_contDiff hf a n) (a n) p (by omega)]
      exact avg_bound (ha n) (ih p (by omega)) x

theorem seq_difference (hf : Continuous f) (ha : ∀ n, 0 < a n)
    (h₀ : ∀ x, |f x| ≤ L 0) (hL : ∀ n, L n / a n ≤ L (n+1))
    (n p : ℕ) (hp : p < n) (x : ℝ) :
    dist (iteratedDeriv p (seq a f n) x) (iteratedDeriv p (seq a f (n+1)) x)
      ≤ L (p+1) * a n := by
  have hd := seq_contDiff hf a n
  have h := seq_bound hf ha h₀ hL n (p+1) hp
  rw [iteratedDeriv_succ] at h
  rw [dist_comm, Real.dist_eq, seq, iteratedDeriv_avg hd _ p hp.le]
  exact avg_difference (ha n) ((contDiff_nat_iff_iteratedDeriv.mp hd).2 p hp)
    ((abs_nonneg _).trans (h 0)) h x

theorem seq_plateau {x y c : ℝ} {R : ℝ} (ha : ∀ n, 0 < a n)
    (hf : ∀ z, |z-x| ≤ R → f z = c)
    (n : ℕ) (hy : |y-x| + ∑ j ∈ Finset.range n, a j ≤ R) :
    seq a f n y = c := by
  induction n generalizing y with
  | zero => exact hf y (by simpa using hy)
  | succ n ih =>
    rw [Finset.sum_range_succ] at hy
    rw [seq]
    apply avg_plateau (ha n)
    intro z hz
    apply ih
    linarith [abs_sub_le z y x]

theorem seq_periodic {T : ℝ} (hf : Function.Periodic f T) (a : ℕ → ℝ) (n : ℕ) :
    Function.Periodic (seq a f n) T := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_periodic ih (a n)

theorem seq_odd (hf : ∀ x, f (-x) = -f x) (a : ℕ → ℝ) (n : ℕ) :
    ∀ x, seq a f n (-x) = -seq a f n x := by
  induction n with
  | zero => exact hf
  | succ n ih => exact avg_odd ih (a n)

end Kirchhoff.Weights.DCBump
