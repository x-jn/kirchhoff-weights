module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform Gaussian control of the frequency error -/

namespace Damping.Clusters
open Real

variable {L A R J : ℝ}

/-- Absorb all accumulated amplification using an explicit high-frequency cutoff. -/
theorem gaussian_absorb (hA : 1 ≤ A) (hL : 14*A ≤ L) (hR : 0 ≤ R) (hR' : R ≤ 1) :
    exp (3*(A*L*R)) * (A * exp (-L^2)) * ((1 + 2*A*L*R)*A) ≤ exp (-L^2/2) := by
  have ha : 0 < A := by linarith
  have hl : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have hA' : A ≤ exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp A)
  have hx : 1 + 2*A*L*R ≤ exp (2*A*L*R) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ exp (3*(A*L*R)) * (exp A * exp (-L^2)) * (exp (2*A*L*R) * exp A) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA' (exp_pos _).le) (exp_pos _).le)
        (mul_le_mul hx hA' ha.le (exp_pos _).le) (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hR' (show 0 ≤ A*L by positivity)
      have h2 := mul_le_mul_of_nonneg_left hl ha.le
      have h3 := mul_le_mul_of_nonneg_right hL hL'.le
      linarith

theorem gaussian_single (hA : 1 ≤ A) (hL : 14*A ≤ L) (hR : 0 ≤ R) (hR' : R ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ A) :
    (exp (3*(A*L*R)) * ((A * exp (-L^2)) * R)) * z ≤ exp (-L^2/2) := by
  have ha : 0 < A := by linarith
  have hl : 0 < L := by linarith
  have h : R*z ≤ (1 + 2*A*L*R)*A :=
    mul_le_mul (hR'.trans (le_add_of_nonneg_right (by positivity))) hz' hz (by positivity)
  refine le_trans ?_ (gaussian_absorb hA hL hR hR')
  rw [← mul_assoc (exp _) (A * exp _), mul_assoc (_ * (A * exp _)) R z]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem gaussian_mixed (hA : 1 ≤ A) (hL : 14*A ≤ L) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hJ : 0 ≤ J) {u z : ℝ} (hu : 0 ≤ u) (_hz : 0 ≤ z) (hz' : z ≤ A) :
    exp (3*(A*L*R)) * (A*exp (-L^2)*R * u +
      (A*exp (-L^2)*J + 2*(A*exp (-L^2)*R)*(A*L*J)) * z) ≤
      exp (-L^2/2) * (u+J) := by
  have ha : 0 < A := by linarith
  have hl : 0 < L := by linarith
  let Q := exp (3*(A*L*R)) * (A * exp (-L^2))
  have he : 0 ≤ Q := by unfold Q; positivity
  have h1 : R ≤ (1 + 2*A*L*R)*A := by
    exact hR'.trans (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) hA)
  have h2 := mul_le_mul_of_nonneg_left hz' (show 0 ≤ 1 + 2*A*L*R by positivity)
  calc
    _ = Q * (R * u + ((1 + 2*A*L*R)*z)*J) := by unfold Q; ring
    _ ≤ Q * (((1 + 2*A*L*R)*A)*u + ((1 + 2*A*L*R)*A)*J) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hu)
        (mul_le_mul_of_nonneg_right h2 hJ)) he
    _ ≤ _ := by
      rw [← mul_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gaussian_absorb hA hL hR hR') (add_nonneg hu hJ)

end Damping.Clusters
