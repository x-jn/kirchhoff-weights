module

public import Unified.ForecastPath
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The possible first exit is included in both estimates

A step bound needs the pair estimate and the parameter restriction
only at its source. The resulting parameter variation includes its
target. Therefore the elliptic product bound applies through the
putative first violating node. There is no assumption of validity at
that node.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Finset

variable {q : ℕ → Parameter} {q₀ : Parameter} {d V ε : ℝ} {N : ℕ}

theorem prevent_exit (small : ℕ → Prop)
    (hd : 0 ≤ d) (hV : (N : ℝ) * d ≤ V) (hinit : ‖q 0 - q₀‖ + V ≤ ε)
    (hstep : ∀ u < N, small u → ‖q u - q₀‖ ≤ ε → ‖q (u+1) - q u‖ ≤ d)
    (himprove : ∀ n ≤ N, (∀ u ≤ n, ‖q u - q₀‖ ≤ ε) → variation q n ≤ V → small n) :
    ∀ n ≤ N, small n ∧ ‖q n - q₀‖ ≤ ε ∧ variation q n ≤ V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hΔ (u : ℕ) (hu : u < n) : ‖q (u+1) - q u‖ ≤ d :=
      have b := ih u hu (hu.le.trans hn)
      hstep u (hu.trans_le hn) b.1 b.2.1
    have hv : variation q n ≤ V :=
      (variation_le hΔ).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hd).trans hV)
    have hq : ‖q n - q₀‖ ≤ ε :=
      (displacement_le q q₀ n).trans ((add_le_add le_rfl hv).trans hinit)
    refine ⟨himprove n hn (fun u hu => ?_) hv, hq, hv⟩
    rcases hu.eq_or_lt with h | h
    · exact h ▸ hq
    · exact (ih u h (h.le.trans hn)).2.1

end Kirchhoff.Unified.Forecast
