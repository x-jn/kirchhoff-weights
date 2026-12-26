module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The initial coefficient estimate from an incoming prepared line

The scalar damping is included at every step, with the same value for
the actual and normalized solutions. Only injectivity of the reduced
transfers is used to transport proportionality backward.
-/

noncomputable section
namespace Damping.Sparse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : ℕ → E →ₗ[ℝ] E} {d : ℕ → ℝ} {z ζ : ℕ → E} {b : ℕ} {e : E →ₗ[ℝ] ℝ}

theorem proportional_incoming
    (hA : ∀ s < b, Function.Injective (A s))
    (hz : ∀ s < b, z (s + 1) = Real.exp (-d s) • A s (z s))
    (hζ : ∀ s < b, ζ (s + 1) = Real.exp (-d s) • A s (ζ s))
    (hline : z b ∈ Submodule.span ℝ ({ζ b} : Set E))
    (hnorm : e (ζ b) = 1) (s : ℕ) (hs : s ≤ b) :
    z s = e (z b) • ζ s := by
  induction hs using Nat.decreasingInduction with
  | self =>
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
    rw [← hc, map_smul, hnorm, smul_eq_mul, mul_one]
  | of_succ i hi ih =>
    apply hA i hi
    rw [map_smul]
    apply (smul_right_injective E (Real.exp_ne_zero (-d i)))
    dsimp only
    rw [← hz i hi, smul_comm (Real.exp _), ← hζ i hi]
    exact ih

/-- The line multiplier can have any fixed uniform bound. Its value
need only be controlled at the inner end of the past band. -/
theorem initial_of_line (x v : E →ₗ[ℝ] ℝ) {C μ H : ℝ}
    (hA : ∀ s < b, Function.Injective (A s))
    (hz : ∀ s < b, z (s + 1) = Real.exp (-d s) • A s (z s))
    (hζ : ∀ s < b, ζ (s + 1) = Real.exp (-d s) • A s (ζ s))
    (hline : z b ∈ Submodule.span ℝ ({ζ b} : Set E))
    (hnorm : e (ζ b) = 1)
    (hend : |e (z b)| ≤ C)
    (hfar : x (ζ 0) ^ 2 + v (ζ 0) ^ 2 ≤ Real.exp (-μ * H) ^ 2) :
    x (z 0) ^ 2 + v (z 0) ^ 2 ≤ (C * Real.exp (-μ * H)) ^ 2 := by
  have hh := proportional_incoming hA hz hζ hline hnorm 0 (Nat.zero_le _)
  rw [hh, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_pow, mul_pow, ← mul_add, mul_pow]
  have hc := pow_le_pow_left₀ (abs_nonneg _) hend 2
  rw [sq_abs] at hc
  exact mul_le_mul hc hfar (by positivity) (sq_nonneg _)

open Filter
open scoped Topology

/-- This form only assumes convergence of the two coordinates at time
zero. Neither the terminal node nor the prepared line has to converge. -/
theorem initial_of_line_limit {α : Type*} {L : Filter α} [L.NeBot]
    (x v : E →ₗ[ℝ] ℝ) {C μ H u w : ℝ} {Z : α → ℕ → E}
    (hx : Tendsto (fun m => x (Z m 0)) L (𝓝 u))
    (hv : Tendsto (fun m => v (Z m 0)) L (𝓝 w))
    (h : ∀ᶠ m in L, ∃ (b : ℕ) (A : ℕ → E →ₗ[ℝ] E) (d : ℕ → ℝ)
          (ζ : ℕ → E) (e : E →ₗ[ℝ] ℝ),
        (∀ s < b, Function.Injective (A s)) ∧
        (∀ s < b, Z m (s+1) = Real.exp (-d s) • A s (Z m s)) ∧
        (∀ s < b, ζ (s+1) = Real.exp (-d s) • A s (ζ s)) ∧
        Z m b ∈ Submodule.span ℝ ({ζ b} : Set E) ∧
        e (ζ b) = 1 ∧ |e (Z m b)| ≤ C ∧
        x (ζ 0)^2 + v (ζ 0)^2 ≤ Real.exp (-μ * H)^2) :
    u^2 + w^2 ≤ (C * Real.exp (-μ * H)) ^ 2 := by
  refine le_of_tendsto ((hx.pow 2).add (hv.pow 2)) ?_
  filter_upwards [h] with m hm
  obtain ⟨b,A,d,ζ,e,hA,hz,hζ,hline,hnorm,hend,hfar⟩ := hm
  exact initial_of_line x v hA hz hζ hline hnorm hend hfar

end Damping.Sparse
