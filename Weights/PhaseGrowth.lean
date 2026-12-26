module

public import Weights.PhaseClock
public import Weights.PhaseSuffix
public import Weights.StageWeightLocal

@[expose] public section

/-!
# Long returns in the past band and the cost outside the two bands

The exceptional mode F₁ has no passive past band. The past of G₁
uses the outgoing half at mark zero. All earlier products are
controlled after absorbing one fixed constant at the first short scale.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Finset Filter
open StageWeight (short eps)

variable {g : ℕ → ℝ} {T : ℕ → Op} {e : ℕ → ℕ} {S H : ℕ → ℝ}
    {B c C μ α : ℝ} {i : Label} {K N r n l : ℕ}

theorem divisor_inside (hg : ∀ j, 1 ≤ g j) (h : r+n ≤ N) :
    divisor g r n ≤ divisor g 0 N := by
  have hh := (divisor_prefix (r := 0) hg).2 (r+n) h
  rw [divisor_add, Nat.zero_add] at hh
  exact (le_mul_of_one_le_left (divisor_pos hg _ _).le (divisor_prefix hg).1).trans hh

def pastLength (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (i : Label) :=
  pastStop S H e i - pastStart S H e K i

/-- The expansion hypothesis is needed just on the portion of the long
stay actually contained in the band. -/
theorem past_growth (hμ : 0 ≤ μ) (hK : 2 ≤ K)
    (hi : 1 ≤ i.1) (hne : i ≠ (1,Letter.F)) (hg : ∀ j, 1 ≤ g j)
    (hs : ∀ j < pastLength S H e K i,
      inStay S H e (4*i.1-4) (pastStart S H e K i + j) → Real.exp (2*μ) ≤ g j) :
    Real.exp (2*μ*H (i.1-1)) ≤ divisor g 0 (pastLength S H e K i) := by
  obtain ⟨s,t,hs₀,hst,ht,hL,hall⟩ := long_interval S H e hK hi hne
  unfold pastLength at *
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL (by positivity))).trans ?_
  refine (divisor_growth (r := s-pastStart S H e K i) ?_).trans
    (divisor_inside hg (by omega))
  intro j hj hj'
  exact hs j (by omega) (hall _ (by omega) (by omega))

theorem prepared_outer {u : Plane} {L : ℝ}
    (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hp : Pull T g N u c)
    (hD : Real.exp (2*μ*L) ≤ divisor g 0 N) :
    ‖prepared T N u 0‖ ≤ B/c * Real.exp (-2*μ*L) := by
  have hz := prepared_bound hg hc hb hp (Nat.zero_le _)
  rw [Nat.sub_zero] at hz
  rw [show -2*μ*L = -(2*μ*L) by ring, Real.exp_neg]
  exact hz.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hD) (by positivity))

/-- All fixed prefactors are absorbed by choosing R once. -/
theorem eventually_absorb {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, C ≤ Real.exp (b * √R) :=
  (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hb)).eventually
    (eventually_ge_atTop C)

/-- Common exponential scale for arbitrary short schedules. -/
def cutoff (α : ℝ) (S : ℕ → ℝ) (l : ℕ) := Real.exp (-α*S l / 4)

theorem cutoff_short (a R α : ℝ) (l : ℕ) :
    cutoff α (short a R) l = eps a R α l := by
  rw [cutoff,eps]
  congr 1
  ring

/-- At all earlier nodes the adjugate has exactly the same cost as the
forward transfer. The short-scale lower bound on H suffices. -/
theorem zeta_far {x : Plane} {O : Op} (hs : 0 ≤ S 0) (hl : S 0 ≤ H l) (hμ : 0 ≤ μ)
    (hα : α/64 ≤ μ/2) (hR : C * B ≤ Real.exp (μ/2 * S 0))
    (hO : ‖O‖ ≤ C * Real.exp (α/64 * H l))
    (hx : ‖x‖ ≤ B * Real.exp (-2*μ*H l)) :
    ‖adjugate O x‖ ≤ Real.exp (-μ * H l) := by
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ μ/2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hα (hs.trans hl)
  refine ((adjugate O).le_opNorm x).trans ?_
  rw [norm_adjugate]
  refine (mul_le_mul hO hx (norm_nonneg _) ((norm_nonneg _).trans hO)).trans ?_
  rw [show C * Real.exp (α/64 * H l) * (B * Real.exp (-2*μ*H l)) =
    C * B * (Real.exp (α/64 * H l) * Real.exp (-2*μ*H l)) by ring]
  refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The future estimate is ε_l^(-1/2), including the propagation beyond
a complete future band. Empty and truncated bands use O = 1. -/
theorem zeta_future {x : Plane} {O : Op} (hl : S 0 ≤ S l) (hα : 0 ≤ α)
    (hR : B ≤ Real.exp (α/16 * S 0))
    (hO : ‖O‖ ≤ Real.exp (α/16 * S l)) (hx : ‖x‖ ≤ B) :
    ‖O x‖ ≤ (√(cutoff α S l))⁻¹ := by
  have h₁ := hR.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ α/16 by positivity)))
  refine (O.le_opNorm x).trans ((mul_le_mul hO (hx.trans h₁) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, cutoff, ← Real.exp_half, ← Real.exp_neg]
  congr 1
  ring

end Kirchhoff.Weights.Phase
