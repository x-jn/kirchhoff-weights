module

public import Damping.Sine
public import Damping.Dini
public import Damping.Statement
public import Damping.GrowthDamping

@[expose] public section

/-!
# Linear multiplier bounds for the string

For the finite-stage construction only the one-step bound on the
envelope and the upper bound on the damping are needed. In particular
there is no extra regularity hypothesis on the damping.
-/

noncomputable section
open Kirchhoff

namespace Damping.String

variable {γ : ℝ → ℝ} {a C R : ℝ} {U : ℕ → ℝ}

theorem damping_bound_of_regular (hγ : RegularDamping γ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n, |γ (freq n)| ≤ G * freq n := by
  obtain ⟨hm, hn, θ, hθ, hr⟩ := hγ
  have h₀ (n : ℕ) := hn n (Nat.cast_nonneg _)
  have h₁ (n : ℕ) := Dini.damping_linear_bound hm hn hθ hr n (Nat.cast_nonneg _)
  have hG := add_nonneg zero_le_one (hn 1 zero_le_one)
  exact ⟨_, by positivity, damping_bound h₀ hG h₁⟩

theorem damping_bound_of_waits (hR : 1 ≤ R) (ha : 1 < a) (hC : 1 ≤ C)
    (hγ : ∀ x ≥ 0, 0 ≤ γ x) (hu : ∀ j, U (j+1) ≤ a * U j)
    (hup : ∀ j, ∀ x, 0 ≤ x → x ≤ C * Waits.freq R a j → 1 + γ x ≤ U j) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n, |γ (freq n)| ≤ G * freq n := by
  have ha₀ := zero_lt_one.trans ha
  have hR₀ := zero_lt_one.trans_le hR
  have hC₀ := zero_lt_one.trans_le hC
  have hU₀ : 0 ≤ U 0 :=
    (add_nonneg zero_le_one (hγ 0 le_rfl)).trans
      (hup 0 0 le_rfl (mul_nonneg hC₀.le (Waits.freq_pos hR₀ ha₀ 0).le))
  refine ⟨a * U 0, mul_nonneg ha₀.le hU₀, ?_⟩
  intro n
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hn ha
  have hcut : freq n ≤ C * Waits.freq R a (j+1) := by
    refine hj'.le.trans ?_
    change a ^ (j+1) ≤ C * (R * a ^ (j+1))
    exact (le_mul_of_one_le_left (by positivity) hR).trans
      (le_mul_of_one_le_left (by positivity) hC)
  have hstep : U (j+1) ≤ a ^ (j+1) * U 0 := by
    simpa only [zero_add] using Waits.geom_step_iterate ha₀.le hu 0 (j+1)
  rw [abs_of_nonneg (hγ _ (freq_pos n).le)]
  calc
    _ ≤ 1 + γ (freq n) := le_add_of_nonneg_left zero_le_one
    _ ≤ U (j+1) := hup _ _ (freq_pos n).le hcut
    _ ≤ a ^ (j+1) * U 0 := hstep
    _ = a * U 0 * a ^ j := by rw [pow_succ]; ring
    _ ≤ a * U 0 * freq n := mul_le_mul_of_nonneg_left hj (mul_nonneg ha₀.le hU₀)

end Damping.String
