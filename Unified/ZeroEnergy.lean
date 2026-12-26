module

public import Unified.ZeroData
public import Damping.Statement

@[expose] public section

/-!
# The high-spectrum condition for the string

The atom at frequency one is included, while the dummy slot at zero
is removed by the high-spectrum indicator. The two exponents of the
frequency are exactly three and one.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set MeasureTheory

variable {φ f g : ℝ → ℝ} {r : ℝ}

theorem weighted_iff :
    Summable (fun n => Real.exp (r * φ (freq n)) * freq n *
      (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2)) ↔
    Damping.HasData Measure.count (fun n : ℕ => (n : ℝ)) (fun z => r * φ z)
      (data f) (data g) := by
  let F (n : ℕ) := (n : ℝ) * Real.exp (r * φ n) *
    (‖(n : ℝ) • data f n‖^2 + ‖data g n‖^2)
  let S := {n : ℕ | 1 ≤ (n : ℝ)}
  have hs (n : ℕ) : ‖S.indicator F (n+1)‖ = Real.exp (r * φ (freq n)) * freq n *
      (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2) := by
    have hm : n+1 ∈ S := by simp [S]
    rw [Set.indicator_of_mem hm,Real.norm_of_nonneg (show 0 ≤ F (n+1) by unfold F; positivity)]
    simp only [F,smul_eq_mul,data_succ,Real.norm_eq_abs,sq_abs,mul_pow,Nat.cast_succ,freq]
    ring
  change _ ↔ IntegrableOn F S Measure.count
  rw [← integrable_indicator_iff (Set.to_countable S).measurableSet,integrable_count_iff]
  constructor
  · intro h
    apply (summable_nat_add_iff 1).mp
    exact h.congr fun n => (hs n).symm
  · intro h
    exact ((summable_nat_add_iff 1).mpr h).congr hs

theorem initialEnergy_iff : InitialEnergy φ r f g ↔
    MemLp f 2 stringMeasure ∧ MemLp g 2 stringMeasure ∧
    Damping.HasData Measure.count (fun n : ℕ => (n : ℝ)) (fun z => r * φ z)
      (data f) (data g) :=
  and_congr_right' (and_congr_right' weighted_iff)

end Kirchhoff.Threshold.Zero

