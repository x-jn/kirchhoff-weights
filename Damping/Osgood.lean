module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Osgood obstruction for a running frequency cutoff

The hypothesis is quantified over all finite ordered partitions, allowing equal
successive values of the weight. No inverse of the weight is differentiated.
-/

open Set MeasureTheory

namespace Damping.Osgood

/-- The lower Stieltjes sums of `1 / n` against `W` on `(1, ∞)` are unbounded.
Only the first `N+1` terms of the chosen partition are used. -/
def Diverges (W n : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ (p : ℕ → ℝ) (N : ℕ), p 0 = 1 ∧ Monotone p ∧
    B < ∑ i ∈ Finset.range N, (W (p (i + 1)) - W (p i)) / n (p (i + 1))

variable {W n : ℝ → ℝ}

theorem diverges_of_dyadic_partial
    (h : ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ j ∈ Finset.range N, (W (2^(j+1)) - W (2^j)) / n (2^(j+1))) :
    Diverges W n := by
  intro B
  obtain ⟨N, hN⟩ := h B
  exact ⟨fun j => 2^j, N, pow_zero _, fun _ _ hj => pow_le_pow_right₀ one_le_two hj, hN⟩

theorem diverges_of_dyadic
    (hW : MonotoneOn W (Ici 1)) (hn : ∀ x ≥ 1, 0 < n x)
    (h : ¬ Summable (fun i : ℕ => (W (2^(i+1)) - W (2^i)) / n (2^(i+1)))) :
    Diverges W n := by
  apply diverges_of_dyadic_partial
  intro B
  by_contra! hB
  apply h
  refine summable_of_sum_range_le (fun i => ?_) hB
  have hp : ∀ k : ℕ, 1 ≤ (2 : ℝ)^k := fun _ => one_le_pow₀ one_le_two
  apply div_nonneg _ (hn _ (hp (i+1))).le
  exact sub_nonneg.mpr (hW (hp i) (hp (i+1)) (pow_le_pow_right₀ one_le_two (Nat.le_succ i)))

end Damping.Osgood
